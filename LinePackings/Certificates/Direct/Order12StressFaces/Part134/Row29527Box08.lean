module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29527Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29527Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29527 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29527_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29527Pattern row29527Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box29527_8_start : Option (Grid 12) := box29527_8_startRows.map Grid.ofRows
private theorem box29527_8_start_eq : (some (angleStart row29527Pattern row29527Cuts (207851678114774, 208221114021707))) = box29527_8_start := by decide +kernel

private def box29527_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_8_start.bind (run row29527Orientation.signs 8 0xa043b072b79190713270734071407310))).map Grid.toRows)
private def box29527_8_gram0_run0 : Option (Grid 12) := box29527_8_gram0_run0Rows.map Grid.ofRows
private theorem box29527_8_gram0_run0_eq : (box29527_8_start.bind (run row29527Orientation.signs 8 0xa043b072b79190713270734071407310)) = box29527_8_gram0_run0 := by decide +kernel

private theorem box29527_8_gram0_run : box29527_8_start.bind (run row29527Orientation.signs 8 0xa043b072b79190713270734071407310) = box29527_8_gram0_run0 :=
  box29527_8_gram0_run0_eq

private def box29527_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_8_gram0_run0 0 0 2 4 (-104740745525693) false).map Grid.toRows)
private def box29527_8_gram0_left : Option (Grid 12) := box29527_8_gram0_leftRows.map Grid.ofRows
private theorem box29527_8_gram0_left_eq : splitChild? row29527Orientation.signs box29527_8_gram0_run0 0 0 2 4 (-104740745525693) false = box29527_8_gram0_left := by decide +kernel

private def box29527_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_8_gram0_run0 0 0 2 4 (-104740745525693) true).map Grid.toRows)
private def box29527_8_gram0_right : Option (Grid 12) := box29527_8_gram0_rightRows.map Grid.ofRows
private theorem box29527_8_gram0_right_eq : splitChild? row29527Orientation.signs box29527_8_gram0_run0 0 0 2 4 (-104740745525693) true = box29527_8_gram0_right := by decide +kernel

private theorem box29527_8_gram1_run : box29527_8_gram0_left.bind (run row29527Orientation.signs 0 0x0) = box29527_8_gram0_left :=
  run_from_zero row29527Orientation.signs 0 box29527_8_gram0_left

private def box29527_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_8_gram0_left 0 0 2 4 (-139059891914524) false).map Grid.toRows)
private def box29527_8_gram1_left : Option (Grid 12) := box29527_8_gram1_leftRows.map Grid.ofRows
private theorem box29527_8_gram1_left_eq : splitChild? row29527Orientation.signs box29527_8_gram0_left 0 0 2 4 (-139059891914524) false = box29527_8_gram1_left := by decide +kernel

private def box29527_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_8_gram0_left 0 0 2 4 (-139059891914524) true).map Grid.toRows)
private def box29527_8_gram1_right : Option (Grid 12) := box29527_8_gram1_rightRows.map Grid.ofRows
private theorem box29527_8_gram1_right_eq : splitChild? row29527Orientation.signs box29527_8_gram0_left 0 0 2 4 (-139059891914524) true = box29527_8_gram1_right := by decide +kernel

private def box29527_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_8_gram1_left.bind (run row29527Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29527_8_gram2_run0 : Option (Grid 12) := box29527_8_gram2_run0Rows.map Grid.ofRows
private theorem box29527_8_gram2_run0_eq : (box29527_8_gram1_left.bind (run row29527Orientation.signs 1 0x4120)) = box29527_8_gram2_run0 := by decide +kernel

private theorem box29527_8_gram2_run : box29527_8_gram1_left.bind (run row29527Orientation.signs 1 0x4120) = box29527_8_gram2_run0 :=
  box29527_8_gram2_run0_eq

def box29527_8_gram2 : Tree 12 := .close 1 0x4120
private theorem box29527_8_gram2_checked : box29527_8_gram2.checkToFrom row29527Orientation.signs (fun _ => false) box29527_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box29527_8_gram2_run (by decide +kernel)

private def box29527_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_8_gram1_right.bind (run row29527Orientation.signs 2 0x84a66472))).map Grid.toRows)
private def box29527_8_gram3_run0 : Option (Grid 12) := box29527_8_gram3_run0Rows.map Grid.ofRows
private theorem box29527_8_gram3_run0_eq : (box29527_8_gram1_right.bind (run row29527Orientation.signs 2 0x84a66472)) = box29527_8_gram3_run0 := by decide +kernel

private theorem box29527_8_gram3_run : box29527_8_gram1_right.bind (run row29527Orientation.signs 2 0x84a66472) = box29527_8_gram3_run0 :=
  box29527_8_gram3_run0_eq

private def box29527_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_8_gram3_run0 0 0 2 4 (-121900318720109) false).map Grid.toRows)
private def box29527_8_gram3_left : Option (Grid 12) := box29527_8_gram3_leftRows.map Grid.ofRows
private theorem box29527_8_gram3_left_eq : splitChild? row29527Orientation.signs box29527_8_gram3_run0 0 0 2 4 (-121900318720109) false = box29527_8_gram3_left := by decide +kernel

private def box29527_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_8_gram3_run0 0 0 2 4 (-121900318720109) true).map Grid.toRows)
private def box29527_8_gram3_right : Option (Grid 12) := box29527_8_gram3_rightRows.map Grid.ofRows
private theorem box29527_8_gram3_right_eq : splitChild? row29527Orientation.signs box29527_8_gram3_run0 0 0 2 4 (-121900318720109) true = box29527_8_gram3_right := by decide +kernel

private def box29527_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_8_gram3_left.bind (run row29527Orientation.signs 32 0x32b8b274b392b482b472b27183218170b2a881b78374ba64b482b672b4728742b642b791b2918140b2a884a6a2648064a6539143b482ba52b2715321b470b2a884a63274a26494735263a653ba52b791b07153217340634071405263914370626342604294706340812063743274a2649043647260429432b4212140))).map Grid.toRows)
private def box29527_8_gram4_run0 : Option (Grid 12) := box29527_8_gram4_run0Rows.map Grid.ofRows
private theorem box29527_8_gram4_run0_eq : (box29527_8_gram3_left.bind (run row29527Orientation.signs 32 0x32b8b274b392b482b472b27183218170b2a881b78374ba64b482b672b4728742b642b791b2918140b2a884a6a2648064a6539143b482ba52b2715321b470b2a884a63274a26494735263a653ba52b791b07153217340634071405263914370626342604294706340812063743274a2649043647260429432b4212140)) = box29527_8_gram4_run0 := by decide +kernel

private def box29527_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_8_gram4_run0.bind (run row29527Orientation.signs 30 0x32b8b274b392b482b472b27183218170b2a881b78374ba64b482b672b4728742b642b791b2918140b2a884a6a2648064a6539143b482ba52b2715321))).map Grid.toRows)
private def box29527_8_gram4_run32 : Option (Grid 12) := box29527_8_gram4_run32Rows.map Grid.ofRows
private theorem box29527_8_gram4_run32_eq : (box29527_8_gram4_run0.bind (run row29527Orientation.signs 30 0x32b8b274b392b482b472b27183218170b2a881b78374ba64b482b672b4728742b642b791b2918140b2a884a6a2648064a6539143b482ba52b2715321)) = box29527_8_gram4_run32 := by decide +kernel

private theorem box29527_8_gram4_run : box29527_8_gram3_left.bind (run row29527Orientation.signs 62 0x32b8b274b392b482b472b27183218170b2a881b78374ba64b482b672b4728742b642b791b2918140b2a884a6a2648064a6539143b482ba52b2715321b470b2a884a63274a26494735263a653ba52b791b07153217340634071405263914370626342604294706340812063743274a2649043647260429432b4212140) = box29527_8_gram4_run32 :=
  run_from_eq row29527Orientation.signs 32 30 0x32b8b274b392b482b472b27183218170b2a881b78374ba64b482b672b4728742b642b791b2918140b2a884a6a2648064a6539143b482ba52b2715321b470b2a884a63274a26494735263a653ba52b791b07153217340634071405263914370626342604294706340812063743274a2649043647260429432b4212140 box29527_8_gram4_run0_eq (box29527_8_gram4_run32_eq)

def box29527_8_gram4 : Tree 12 := .close 62 0x32b8b274b392b482b472b27183218170b2a881b78374ba64b482b672b4728742b642b791b2918140b2a884a6a2648064a6539143b482ba52b2715321b470b2a884a63274a26494735263a653ba52b791b07153217340634071405263914370626342604294706340812063743274a2649043647260429432b4212140
private theorem box29527_8_gram4_checked : box29527_8_gram4.checkToFrom row29527Orientation.signs (fun _ => false) box29527_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box29527_8_gram4_run (by decide +kernel)

private def box29527_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_8_gram3_right.bind (run row29527Orientation.signs 32 0x217661b571b461b4b684b793b653b143b392b48286728472874287b1b791b281b4708120b4a881b7b08784a6b3a5a364a653874286428042ba32913287b1b791b0715321817021408420b2a881b7a364526391432143b39280429432ba70a74073406340324071406320b2a884a63274a0648064a08280727062ba528742864263426042b791b0717340714084a6a264647286427042))).map Grid.toRows)
private def box29527_8_gram5_run0 : Option (Grid 12) := box29527_8_gram5_run0Rows.map Grid.ofRows
private theorem box29527_8_gram5_run0_eq : (box29527_8_gram3_right.bind (run row29527Orientation.signs 32 0x217661b571b461b4b684b793b653b143b392b48286728472874287b1b791b281b4708120b4a881b7b08784a6b3a5a364a653874286428042ba32913287b1b791b0715321817021408420b2a881b7a364526391432143b39280429432ba70a74073406340324071406320b2a884a63274a0648064a08280727062ba528742864263426042b791b0717340714084a6a264647286427042)) = box29527_8_gram5_run0 := by decide +kernel

private def box29527_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_8_gram5_run0.bind (run row29527Orientation.signs 32 0x217661b571b461b4b684b793b653b143b392b48286728472874287b1b791b281b4708120b4a881b7b08784a6b3a5a364a653874286428042ba32913287b1b791b0715321817021408420b2a881b7a364526391432143))).map Grid.toRows)
private def box29527_8_gram5_run32 : Option (Grid 12) := box29527_8_gram5_run32Rows.map Grid.ofRows
private theorem box29527_8_gram5_run32_eq : (box29527_8_gram5_run0.bind (run row29527Orientation.signs 32 0x217661b571b461b4b684b793b653b143b392b48286728472874287b1b791b281b4708120b4a881b7b08784a6b3a5a364a653874286428042ba32913287b1b791b0715321817021408420b2a881b7a364526391432143)) = box29527_8_gram5_run32 := by decide +kernel

private def box29527_8_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_8_gram5_run32.bind (run row29527Orientation.signs 11 0x217661b571b461b4b684b793b653b143b392b4828672))).map Grid.toRows)
private def box29527_8_gram5_run64 : Option (Grid 12) := box29527_8_gram5_run64Rows.map Grid.ofRows
private theorem box29527_8_gram5_run64_eq : (box29527_8_gram5_run32.bind (run row29527Orientation.signs 11 0x217661b571b461b4b684b793b653b143b392b4828672)) = box29527_8_gram5_run64 := by decide +kernel

private theorem box29527_8_gram5_run : box29527_8_gram3_right.bind (run row29527Orientation.signs 75 0x217661b571b461b4b684b793b653b143b392b48286728472874287b1b791b281b4708120b4a881b7b08784a6b3a5a364a653874286428042ba32913287b1b791b0715321817021408420b2a881b7a364526391432143b39280429432ba70a74073406340324071406320b2a884a63274a0648064a08280727062ba528742864263426042b791b0717340714084a6a264647286427042) = box29527_8_gram5_run64 :=
  run_from_eq row29527Orientation.signs 32 43 0x217661b571b461b4b684b793b653b143b392b48286728472874287b1b791b281b4708120b4a881b7b08784a6b3a5a364a653874286428042ba32913287b1b791b0715321817021408420b2a881b7a364526391432143b39280429432ba70a74073406340324071406320b2a884a63274a0648064a08280727062ba528742864263426042b791b0717340714084a6a264647286427042 box29527_8_gram5_run0_eq (run_from_eq row29527Orientation.signs 32 11 0x217661b571b461b4b684b793b653b143b392b48286728472874287b1b791b281b4708120b4a881b7b08784a6b3a5a364a653874286428042ba32913287b1b791b0715321817021408420b2a881b7a364526391432143 box29527_8_gram5_run32_eq (box29527_8_gram5_run64_eq))

def box29527_8_gram5 : Tree 12 := .close 75 0x217661b571b461b4b684b793b653b143b392b48286728472874287b1b791b281b4708120b4a881b7b08784a6b3a5a364a653874286428042ba32913287b1b791b0715321817021408420b2a881b7a364526391432143b39280429432ba70a74073406340324071406320b2a884a63274a0648064a08280727062ba528742864263426042b791b0717340714084a6a264647286427042
private theorem box29527_8_gram5_checked : box29527_8_gram5.checkToFrom row29527Orientation.signs (fun _ => false) box29527_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box29527_8_gram5_run (by decide +kernel)

def box29527_8_gram3 : Tree 12 := .split 2 0x84a66472 2 4 (-121900318720109) box29527_8_gram4 box29527_8_gram5
private theorem box29527_8_gram3_checked : box29527_8_gram3.checkToFrom row29527Orientation.signs (fun _ => false) box29527_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box29527_8_gram3_run box29527_8_gram3_left_eq box29527_8_gram3_right_eq box29527_8_gram4_checked box29527_8_gram5_checked

def box29527_8_gram1 : Tree 12 := .split 0 0x0 2 4 (-139059891914524) box29527_8_gram2 box29527_8_gram3
private theorem box29527_8_gram1_checked : box29527_8_gram1.checkToFrom row29527Orientation.signs (fun _ => false) box29527_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box29527_8_gram1_run box29527_8_gram1_left_eq box29527_8_gram1_right_eq box29527_8_gram2_checked box29527_8_gram3_checked

private theorem box29527_8_gram6_run : box29527_8_gram0_right.bind (run row29527Orientation.signs 0 0x0) = box29527_8_gram0_right :=
  run_from_zero row29527Orientation.signs 0 box29527_8_gram0_right

private def box29527_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_8_gram0_right 0 0 2 4 (-67182417224228) false).map Grid.toRows)
private def box29527_8_gram6_left : Option (Grid 12) := box29527_8_gram6_leftRows.map Grid.ofRows
private theorem box29527_8_gram6_left_eq : splitChild? row29527Orientation.signs box29527_8_gram0_right 0 0 2 4 (-67182417224228) false = box29527_8_gram6_left := by decide +kernel

private def box29527_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_8_gram0_right 0 0 2 4 (-67182417224228) true).map Grid.toRows)
private def box29527_8_gram6_right : Option (Grid 12) := box29527_8_gram6_rightRows.map Grid.ofRows
private theorem box29527_8_gram6_right_eq : splitChild? row29527Orientation.signs box29527_8_gram0_right 0 0 2 4 (-67182417224228) true = box29527_8_gram6_right := by decide +kernel

private def box29527_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_8_gram6_left.bind (run row29527Orientation.signs 14 0x84a68064864284a6864284a6327494738642734084a6647260727042))).map Grid.toRows)
private def box29527_8_gram7_run0 : Option (Grid 12) := box29527_8_gram7_run0Rows.map Grid.ofRows
private theorem box29527_8_gram7_run0_eq : (box29527_8_gram6_left.bind (run row29527Orientation.signs 14 0x84a68064864284a6864284a6327494738642734084a6647260727042)) = box29527_8_gram7_run0 := by decide +kernel

private theorem box29527_8_gram7_run : box29527_8_gram6_left.bind (run row29527Orientation.signs 14 0x84a68064864284a6864284a6327494738642734084a6647260727042) = box29527_8_gram7_run0 :=
  box29527_8_gram7_run0_eq

private def box29527_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_8_gram7_run0 0 0 2 4 (-85961581374961) false).map Grid.toRows)
private def box29527_8_gram7_left : Option (Grid 12) := box29527_8_gram7_leftRows.map Grid.ofRows
private theorem box29527_8_gram7_left_eq : splitChild? row29527Orientation.signs box29527_8_gram7_run0 0 0 2 4 (-85961581374961) false = box29527_8_gram7_left := by decide +kernel

private def box29527_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29527Orientation.signs box29527_8_gram7_run0 0 0 2 4 (-85961581374961) true).map Grid.toRows)
private def box29527_8_gram7_right : Option (Grid 12) := box29527_8_gram7_rightRows.map Grid.ofRows
private theorem box29527_8_gram7_right_eq : splitChild? row29527Orientation.signs box29527_8_gram7_run0 0 0 2 4 (-85961581374961) true = box29527_8_gram7_right := by decide +kernel

private def box29527_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_8_gram7_left.bind (run row29527Orientation.signs 27 0x61a861a5a16581a4a684614386428170876087406340a14081407140a1308420639784a6a086a0648064647287429642864270426042))).map Grid.toRows)
private def box29527_8_gram8_run0 : Option (Grid 12) := box29527_8_gram8_run0Rows.map Grid.ofRows
private theorem box29527_8_gram8_run0_eq : (box29527_8_gram7_left.bind (run row29527Orientation.signs 27 0x61a861a5a16581a4a684614386428170876087406340a14081407140a1308420639784a6a086a0648064647287429642864270426042)) = box29527_8_gram8_run0 := by decide +kernel

private theorem box29527_8_gram8_run : box29527_8_gram7_left.bind (run row29527Orientation.signs 27 0x61a861a5a16581a4a684614386428170876087406340a14081407140a1308420639784a6a086a0648064647287429642864270426042) = box29527_8_gram8_run0 :=
  box29527_8_gram8_run0_eq

def box29527_8_gram8 : Tree 12 := .close 27 0x61a861a5a16581a4a684614386428170876087406340a14081407140a1308420639784a6a086a0648064647287429642864270426042
private theorem box29527_8_gram8_checked : box29527_8_gram8.checkToFrom row29527Orientation.signs (fun _ => false) box29527_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box29527_8_gram8_run (by decide +kernel)

private def box29527_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_8_gram7_right.bind (run row29527Orientation.signs 17 0x20a8a08686a46094a684a284a264a064904394726472864280426042943232408420))).map Grid.toRows)
private def box29527_8_gram9_run0 : Option (Grid 12) := box29527_8_gram9_run0Rows.map Grid.ofRows
private theorem box29527_8_gram9_run0_eq : (box29527_8_gram7_right.bind (run row29527Orientation.signs 17 0x20a8a08686a46094a684a284a264a064904394726472864280426042943232408420)) = box29527_8_gram9_run0 := by decide +kernel

private theorem box29527_8_gram9_run : box29527_8_gram7_right.bind (run row29527Orientation.signs 17 0x20a8a08686a46094a684a284a264a064904394726472864280426042943232408420) = box29527_8_gram9_run0 :=
  box29527_8_gram9_run0_eq

def box29527_8_gram9 : Tree 12 := .close 17 0x20a8a08686a46094a684a284a264a064904394726472864280426042943232408420
private theorem box29527_8_gram9_checked : box29527_8_gram9.checkToFrom row29527Orientation.signs (fun _ => false) box29527_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box29527_8_gram9_run (by decide +kernel)

def box29527_8_gram7 : Tree 12 := .split 14 0x84a68064864284a6864284a6327494738642734084a6647260727042 2 4 (-85961581374961) box29527_8_gram8 box29527_8_gram9
private theorem box29527_8_gram7_checked : box29527_8_gram7.checkToFrom row29527Orientation.signs (fun _ => false) box29527_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box29527_8_gram7_run box29527_8_gram7_left_eq box29527_8_gram7_right_eq box29527_8_gram8_checked box29527_8_gram9_checked

private def box29527_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29527_8_gram6_right.bind (run row29527Orientation.signs 3 0x947294323240))).map Grid.toRows)
private def box29527_8_gram10_run0 : Option (Grid 12) := box29527_8_gram10_run0Rows.map Grid.ofRows
private theorem box29527_8_gram10_run0_eq : (box29527_8_gram6_right.bind (run row29527Orientation.signs 3 0x947294323240)) = box29527_8_gram10_run0 := by decide +kernel

private theorem box29527_8_gram10_run : box29527_8_gram6_right.bind (run row29527Orientation.signs 3 0x947294323240) = box29527_8_gram10_run0 :=
  box29527_8_gram10_run0_eq

def box29527_8_gram10 : Tree 12 := .close 3 0x947294323240
private theorem box29527_8_gram10_checked : box29527_8_gram10.checkToFrom row29527Orientation.signs (fun _ => false) box29527_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box29527_8_gram10_run (by decide +kernel)

def box29527_8_gram6 : Tree 12 := .split 0 0x0 2 4 (-67182417224228) box29527_8_gram7 box29527_8_gram10
private theorem box29527_8_gram6_checked : box29527_8_gram6.checkToFrom row29527Orientation.signs (fun _ => false) box29527_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box29527_8_gram6_run box29527_8_gram6_left_eq box29527_8_gram6_right_eq box29527_8_gram7_checked box29527_8_gram10_checked

def box29527_8_gram0 : Tree 12 := .split 8 0xa043b072b79190713270734071407310 2 4 (-104740745525693) box29527_8_gram1 box29527_8_gram6
private theorem box29527_8_gram0_checked : box29527_8_gram0.checkToFrom row29527Orientation.signs (fun _ => false) box29527_8_start = true :=
  Tree.checkToFrom_split_eq box29527_8_gram0_run box29527_8_gram0_left_eq box29527_8_gram0_right_eq box29527_8_gram1_checked box29527_8_gram6_checked

def box29527_8 : CoherenceTree 12 := .box box29527_8_gram0

theorem box29527_8_checked : box29527_8.withAngles row29527Pattern row29527Orientation.signs row29527Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29527Pattern) (s := row29527Orientation.signs) (cuts := row29527Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box29527_8_gram0)
    box29527_8_start_eq box29527_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
