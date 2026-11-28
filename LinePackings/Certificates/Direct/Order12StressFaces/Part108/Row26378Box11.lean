module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26378Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26378Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26378 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26378_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26378Pattern row26378Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box26378_11_start : Option (Grid 12) := box26378_11_startRows.map Grid.ofRows
private theorem box26378_11_start_eq : (some (angleStart row26378Pattern row26378Cuts (209329421742506, 209698857649439))) = box26378_11_start := by decide +kernel

private def box26378_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_11_start.bind (run row26378Orientation.signs 18 0xa29792a7a29773953210b39892a7a29773a571a5b795b395a043904354615261b0615061))).map Grid.toRows)
private def box26378_11_gram0_run0 : Option (Grid 12) := box26378_11_gram0_run0Rows.map Grid.ofRows
private theorem box26378_11_gram0_run0_eq : (box26378_11_start.bind (run row26378Orientation.signs 18 0xa29792a7a29773953210b39892a7a29773a571a5b795b395a043904354615261b0615061)) = box26378_11_gram0_run0 := by decide +kernel

private theorem box26378_11_gram0_run : box26378_11_start.bind (run row26378Orientation.signs 18 0xa29792a7a29773953210b39892a7a29773a571a5b795b395a043904354615261b0615061) = box26378_11_gram0_run0 :=
  box26378_11_gram0_run0_eq

private def box26378_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_11_gram0_run0 0 0 4 5 (129400946044848) false).map Grid.toRows)
private def box26378_11_gram0_left : Option (Grid 12) := box26378_11_gram0_leftRows.map Grid.ofRows
private theorem box26378_11_gram0_left_eq : splitChild? row26378Orientation.signs box26378_11_gram0_run0 0 0 4 5 (129400946044848) false = box26378_11_gram0_left := by decide +kernel

private def box26378_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_11_gram0_run0 0 0 4 5 (129400946044848) true).map Grid.toRows)
private def box26378_11_gram0_right : Option (Grid 12) := box26378_11_gram0_rightRows.map Grid.ofRows
private theorem box26378_11_gram0_right_eq : splitChild? row26378Orientation.signs box26378_11_gram0_run0 0 0 4 5 (129400946044848) true = box26378_11_gram0_right := by decide +kernel

private theorem box26378_11_gram1_run : box26378_11_gram0_left.bind (run row26378Orientation.signs 0 0x0) = box26378_11_gram0_left :=
  run_from_zero row26378Orientation.signs 0 box26378_11_gram0_left

private def box26378_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_11_gram0_left 0 0 4 5 (93695463457501) false).map Grid.toRows)
private def box26378_11_gram1_left : Option (Grid 12) := box26378_11_gram1_leftRows.map Grid.ofRows
private theorem box26378_11_gram1_left_eq : splitChild? row26378Orientation.signs box26378_11_gram0_left 0 0 4 5 (93695463457501) false = box26378_11_gram1_left := by decide +kernel

private def box26378_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_11_gram0_left 0 0 4 5 (93695463457501) true).map Grid.toRows)
private def box26378_11_gram1_right : Option (Grid 12) := box26378_11_gram1_rightRows.map Grid.ofRows
private theorem box26378_11_gram1_right_eq : splitChild? row26378Orientation.signs box26378_11_gram0_left 0 0 4 5 (93695463457501) true = box26378_11_gram1_right := by decide +kernel

private def box26378_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_11_gram1_left.bind (run row26378Orientation.signs 32 0x42b6b253a2712130527332a0a271213054a1a3413250b4a57395a195719573549154a0549054b093b2735273ba535341a04150413250a4957495a395739573545273b75354a15341504132a074957395a195935473549154a05454a1a341a0417495a1959154a4515041))).map Grid.toRows)
private def box26378_11_gram2_run0 : Option (Grid 12) := box26378_11_gram2_run0Rows.map Grid.ofRows
private theorem box26378_11_gram2_run0_eq : (box26378_11_gram1_left.bind (run row26378Orientation.signs 32 0x42b6b253a2712130527332a0a271213054a1a3413250b4a57395a195719573549154a0549054b093b2735273ba535341a04150413250a4957495a395739573545273b75354a15341504132a074957395a195935473549154a05454a1a341a0417495a1959154a4515041)) = box26378_11_gram2_run0 := by decide +kernel

private def box26378_11_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_11_gram2_run0.bind (run row26378Orientation.signs 21 0x42b6b253a2712130527332a0a271213054a1a3413250b4a57395a195719573549154a0549054b093b273))).map Grid.toRows)
private def box26378_11_gram2_run32 : Option (Grid 12) := box26378_11_gram2_run32Rows.map Grid.ofRows
private theorem box26378_11_gram2_run32_eq : (box26378_11_gram2_run0.bind (run row26378Orientation.signs 21 0x42b6b253a2712130527332a0a271213054a1a3413250b4a57395a195719573549154a0549054b093b273)) = box26378_11_gram2_run32 := by decide +kernel

private theorem box26378_11_gram2_run : box26378_11_gram1_left.bind (run row26378Orientation.signs 53 0x42b6b253a2712130527332a0a271213054a1a3413250b4a57395a195719573549154a0549054b093b2735273ba535341a04150413250a4957495a395739573545273b75354a15341504132a074957395a195935473549154a05454a1a341a0417495a1959154a4515041) = box26378_11_gram2_run32 :=
  run_from_eq row26378Orientation.signs 32 21 0x42b6b253a2712130527332a0a271213054a1a3413250b4a57395a195719573549154a0549054b093b2735273ba535341a04150413250a4957495a395739573545273b75354a15341504132a074957395a195935473549154a05454a1a341a0417495a1959154a4515041 box26378_11_gram2_run0_eq (box26378_11_gram2_run32_eq)

private def box26378_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_11_gram2_run32 0 0 4 5 (78308232426740) false).map Grid.toRows)
private def box26378_11_gram2_left : Option (Grid 12) := box26378_11_gram2_leftRows.map Grid.ofRows
private theorem box26378_11_gram2_left_eq : splitChild? row26378Orientation.signs box26378_11_gram2_run32 0 0 4 5 (78308232426740) false = box26378_11_gram2_left := by decide +kernel

private def box26378_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_11_gram2_run32 0 0 4 5 (78308232426740) true).map Grid.toRows)
private def box26378_11_gram2_right : Option (Grid 12) := box26378_11_gram2_rightRows.map Grid.ofRows
private theorem box26378_11_gram2_right_eq : splitChild? row26378Orientation.signs box26378_11_gram2_run32 0 0 4 5 (78308232426740) true = box26378_11_gram2_right := by decide +kernel

private def box26378_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_11_gram2_left.bind (run row26378Orientation.signs 29 0xb054b462b05254a152a142a021a0b2502150a2405240b09842b6b4a5a19552a45094a2749154a054b253804384a1a45174515341504142a032a0))).map Grid.toRows)
private def box26378_11_gram3_run0 : Option (Grid 12) := box26378_11_gram3_run0Rows.map Grid.ofRows
private theorem box26378_11_gram3_run0_eq : (box26378_11_gram2_left.bind (run row26378Orientation.signs 29 0xb054b462b05254a152a142a021a0b2502150a2405240b09842b6b4a5a19552a45094a2749154a054b253804384a1a45174515341504142a032a0)) = box26378_11_gram3_run0 := by decide +kernel

private theorem box26378_11_gram3_run : box26378_11_gram2_left.bind (run row26378Orientation.signs 29 0xb054b462b05254a152a142a021a0b2502150a2405240b09842b6b4a5a19552a45094a2749154a054b253804384a1a45174515341504142a032a0) = box26378_11_gram3_run0 :=
  box26378_11_gram3_run0_eq

def box26378_11_gram3 : Tree 12 := .close 29 0xb054b462b05254a152a142a021a0b2502150a2405240b09842b6b4a5a19552a45094a2749154a054b253804384a1a45174515341504142a032a0
private theorem box26378_11_gram3_checked : box26378_11_gram3.checkToFrom row26378Orientation.signs (fun _ => false) box26378_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box26378_11_gram3_run (by decide +kernel)

private def box26378_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_11_gram2_right.bind (run row26378Orientation.signs 32 0xb064b0536072b462b0527642704242a0b250a2405240b3a842b6b4a5ba75a05470545273ba53b753b253b0533250b3a8a4957495a3957395b093527353415041))).map Grid.toRows)
private def box26378_11_gram4_run0 : Option (Grid 12) := box26378_11_gram4_run0Rows.map Grid.ofRows
private theorem box26378_11_gram4_run0_eq : (box26378_11_gram2_right.bind (run row26378Orientation.signs 32 0xb064b0536072b462b0527642704242a0b250a2405240b3a842b6b4a5ba75a05470545273ba53b753b253b0533250b3a8a4957495a3957395b093527353415041)) = box26378_11_gram4_run0 := by decide +kernel

private theorem box26378_11_gram4_run : box26378_11_gram2_right.bind (run row26378Orientation.signs 32 0xb064b0536072b462b0527642704242a0b250a2405240b3a842b6b4a5ba75a05470545273ba53b753b253b0533250b3a8a4957495a3957395b093527353415041) = box26378_11_gram4_run0 :=
  box26378_11_gram4_run0_eq

def box26378_11_gram4 : Tree 12 := .close 32 0xb064b0536072b462b0527642704242a0b250a2405240b3a842b6b4a5ba75a05470545273ba53b753b253b0533250b3a8a4957495a3957395b093527353415041
private theorem box26378_11_gram4_checked : box26378_11_gram4.checkToFrom row26378Orientation.signs (fun _ => false) box26378_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box26378_11_gram4_run (by decide +kernel)

def box26378_11_gram2 : Tree 12 := .split 53 0x42b6b253a2712130527332a0a271213054a1a3413250b4a57395a195719573549154a0549054b093b2735273ba535341a04150413250a4957495a395739573545273b75354a15341504132a074957395a195935473549154a05454a1a341a0417495a1959154a4515041 4 5 (78308232426740) box26378_11_gram3 box26378_11_gram4
private theorem box26378_11_gram2_checked : box26378_11_gram2.checkToFrom row26378Orientation.signs (fun _ => false) box26378_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box26378_11_gram2_run box26378_11_gram2_left_eq box26378_11_gram2_right_eq box26378_11_gram3_checked box26378_11_gram4_checked

private def box26378_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_11_gram1_right.bind (run row26378Orientation.signs 13 0x3250b3a852a45273ba53b043b4a5a4957495a395739553415041))).map Grid.toRows)
private def box26378_11_gram5_run0 : Option (Grid 12) := box26378_11_gram5_run0Rows.map Grid.ofRows
private theorem box26378_11_gram5_run0_eq : (box26378_11_gram1_right.bind (run row26378Orientation.signs 13 0x3250b3a852a45273ba53b043b4a5a4957495a395739553415041)) = box26378_11_gram5_run0 := by decide +kernel

private theorem box26378_11_gram5_run : box26378_11_gram1_right.bind (run row26378Orientation.signs 13 0x3250b3a852a45273ba53b043b4a5a4957495a395739553415041) = box26378_11_gram5_run0 :=
  box26378_11_gram5_run0_eq

private def box26378_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_11_gram5_run0 0 0 4 5 (111548204751174) false).map Grid.toRows)
private def box26378_11_gram5_left : Option (Grid 12) := box26378_11_gram5_leftRows.map Grid.ofRows
private theorem box26378_11_gram5_left_eq : splitChild? row26378Orientation.signs box26378_11_gram5_run0 0 0 4 5 (111548204751174) false = box26378_11_gram5_left := by decide +kernel

private def box26378_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_11_gram5_run0 0 0 4 5 (111548204751174) true).map Grid.toRows)
private def box26378_11_gram5_right : Option (Grid 12) := box26378_11_gram5_rightRows.map Grid.ofRows
private theorem box26378_11_gram5_right_eq : splitChild? row26378Orientation.signs box26378_11_gram5_run0 0 0 4 5 (111548204751174) true = box26378_11_gram5_right := by decide +kernel

private def box26378_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_11_gram5_left.bind (run row26378Orientation.signs 32 0x5240542042b6b4a5ba7552b3b253b7323250b3a8ba7552b35273b753b2533250b3a8ba7552a473545273ba53b753425342a0b3a8a4957495a3957395a2749354a0545273425353415041))).map Grid.toRows)
private def box26378_11_gram6_run0 : Option (Grid 12) := box26378_11_gram6_run0Rows.map Grid.ofRows
private theorem box26378_11_gram6_run0_eq : (box26378_11_gram5_left.bind (run row26378Orientation.signs 32 0x5240542042b6b4a5ba7552b3b253b7323250b3a8ba7552b35273b753b2533250b3a8ba7552a473545273ba53b753425342a0b3a8a4957495a3957395a2749354a0545273425353415041)) = box26378_11_gram6_run0 := by decide +kernel

private def box26378_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_11_gram6_run0.bind (run row26378Orientation.signs 5 0x5240542042b6b4a5ba75))).map Grid.toRows)
private def box26378_11_gram6_run32 : Option (Grid 12) := box26378_11_gram6_run32Rows.map Grid.ofRows
private theorem box26378_11_gram6_run32_eq : (box26378_11_gram6_run0.bind (run row26378Orientation.signs 5 0x5240542042b6b4a5ba75)) = box26378_11_gram6_run32 := by decide +kernel

private theorem box26378_11_gram6_run : box26378_11_gram5_left.bind (run row26378Orientation.signs 37 0x5240542042b6b4a5ba7552b3b253b7323250b3a8ba7552b35273b753b2533250b3a8ba7552a473545273ba53b753425342a0b3a8a4957495a3957395a2749354a0545273425353415041) = box26378_11_gram6_run32 :=
  run_from_eq row26378Orientation.signs 32 5 0x5240542042b6b4a5ba7552b3b253b7323250b3a8ba7552b35273b753b2533250b3a8ba7552a473545273ba53b753425342a0b3a8a4957495a3957395a2749354a0545273425353415041 box26378_11_gram6_run0_eq (box26378_11_gram6_run32_eq)

def box26378_11_gram6 : Tree 12 := .close 37 0x5240542042b6b4a5ba7552b3b253b7323250b3a8ba7552b35273b753b2533250b3a8ba7552a473545273ba53b753425342a0b3a8a4957495a3957395a2749354a0545273425353415041
private theorem box26378_11_gram6_checked : box26378_11_gram6.checkToFrom row26378Orientation.signs (fun _ => false) box26378_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box26378_11_gram6_run (by decide +kernel)

private def box26378_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_11_gram5_right.bind (run row26378Orientation.signs 24 0x207552b33250b3a8ba7552b3b2735273ba53b7327350b25032505210b3a8a395935470545273b753b053534150412130))).map Grid.toRows)
private def box26378_11_gram7_run0 : Option (Grid 12) := box26378_11_gram7_run0Rows.map Grid.ofRows
private theorem box26378_11_gram7_run0_eq : (box26378_11_gram5_right.bind (run row26378Orientation.signs 24 0x207552b33250b3a8ba7552b3b2735273ba53b7327350b25032505210b3a8a395935470545273b753b053534150412130)) = box26378_11_gram7_run0 := by decide +kernel

private theorem box26378_11_gram7_run : box26378_11_gram5_right.bind (run row26378Orientation.signs 24 0x207552b33250b3a8ba7552b3b2735273ba53b7327350b25032505210b3a8a395935470545273b753b053534150412130) = box26378_11_gram7_run0 :=
  box26378_11_gram7_run0_eq

def box26378_11_gram7 : Tree 12 := .close 24 0x207552b33250b3a8ba7552b3b2735273ba53b7327350b25032505210b3a8a395935470545273b753b053534150412130
private theorem box26378_11_gram7_checked : box26378_11_gram7.checkToFrom row26378Orientation.signs (fun _ => false) box26378_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box26378_11_gram7_run (by decide +kernel)

def box26378_11_gram5 : Tree 12 := .split 13 0x3250b3a852a45273ba53b043b4a5a4957495a395739553415041 4 5 (111548204751174) box26378_11_gram6 box26378_11_gram7
private theorem box26378_11_gram5_checked : box26378_11_gram5.checkToFrom row26378Orientation.signs (fun _ => false) box26378_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box26378_11_gram5_run box26378_11_gram5_left_eq box26378_11_gram5_right_eq box26378_11_gram6_checked box26378_11_gram7_checked

def box26378_11_gram1 : Tree 12 := .split 0 0x0 4 5 (93695463457501) box26378_11_gram2 box26378_11_gram5
private theorem box26378_11_gram1_checked : box26378_11_gram1.checkToFrom row26378Orientation.signs (fun _ => false) box26378_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box26378_11_gram1_run box26378_11_gram1_left_eq box26378_11_gram1_right_eq box26378_11_gram2_checked box26378_11_gram5_checked

private def box26378_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_11_gram0_right.bind (run row26378Orientation.signs 27 0x407550747032745073503250521054977495739550747054527353415041745032505210549774952160745074a57053605153415041))).map Grid.toRows)
private def box26378_11_gram8_run0 : Option (Grid 12) := box26378_11_gram8_run0Rows.map Grid.ofRows
private theorem box26378_11_gram8_run0_eq : (box26378_11_gram0_right.bind (run row26378Orientation.signs 27 0x407550747032745073503250521054977495739550747054527353415041745032505210549774952160745074a57053605153415041)) = box26378_11_gram8_run0 := by decide +kernel

private theorem box26378_11_gram8_run : box26378_11_gram0_right.bind (run row26378Orientation.signs 27 0x407550747032745073503250521054977495739550747054527353415041745032505210549774952160745074a57053605153415041) = box26378_11_gram8_run0 :=
  box26378_11_gram8_run0_eq

def box26378_11_gram8 : Tree 12 := .close 27 0x407550747032745073503250521054977495739550747054527353415041745032505210549774952160745074a57053605153415041
private theorem box26378_11_gram8_checked : box26378_11_gram8.checkToFrom row26378Orientation.signs (fun _ => false) box26378_11_gram0_right = true :=
  Tree.checkToFrom_close_eq box26378_11_gram8_run (by decide +kernel)

def box26378_11_gram0 : Tree 12 := .split 18 0xa29792a7a29773953210b39892a7a29773a571a5b795b395a043904354615261b0615061 4 5 (129400946044848) box26378_11_gram1 box26378_11_gram8
private theorem box26378_11_gram0_checked : box26378_11_gram0.checkToFrom row26378Orientation.signs (fun _ => false) box26378_11_start = true :=
  Tree.checkToFrom_split_eq box26378_11_gram0_run box26378_11_gram0_left_eq box26378_11_gram0_right_eq box26378_11_gram1_checked box26378_11_gram8_checked

def box26378_11 : CoherenceTree 12 := .box box26378_11_gram0

theorem box26378_11_checked : box26378_11.withAngles row26378Pattern row26378Orientation.signs row26378Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26378Pattern) (s := row26378Orientation.signs) (cuts := row26378Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box26378_11_gram0)
    box26378_11_start_eq box26378_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
