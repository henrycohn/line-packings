module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14882Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14882Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14882 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14882_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14882Pattern row14882Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box14882_10_start : Option (Grid 12) := box14882_10_startRows.map Grid.ofRows
private theorem box14882_10_start_eq : (some (angleStart row14882Pattern row14882Cuts (207482242207841, 207851678114774))) = box14882_10_start := by decide +kernel

private def box14882_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_10_start.bind (run row14882Orientation.signs 5 0x928675b35183b9733210))).map Grid.toRows)
private def box14882_10_gram0_run0 : Option (Grid 12) := box14882_10_gram0_run0Rows.map Grid.ofRows
private theorem box14882_10_gram0_run0_eq : (box14882_10_start.bind (run row14882Orientation.signs 5 0x928675b35183b9733210)) = box14882_10_gram0_run0 := by decide +kernel

private theorem box14882_10_gram0_run : box14882_10_start.bind (run row14882Orientation.signs 5 0x928675b35183b9733210) = box14882_10_gram0_run0 :=
  box14882_10_gram0_run0_eq

private def box14882_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_10_gram0_run0 0 0 2 7 (114965182942012) false).map Grid.toRows)
private def box14882_10_gram0_left : Option (Grid 12) := box14882_10_gram0_leftRows.map Grid.ofRows
private theorem box14882_10_gram0_left_eq : splitChild? row14882Orientation.signs box14882_10_gram0_run0 0 0 2 7 (114965182942012) false = box14882_10_gram0_left := by decide +kernel

private def box14882_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_10_gram0_run0 0 0 2 7 (114965182942012) true).map Grid.toRows)
private def box14882_10_gram0_right : Option (Grid 12) := box14882_10_gram0_rightRows.map Grid.ofRows
private theorem box14882_10_gram0_right_eq : splitChild? row14882Orientation.signs box14882_10_gram0_run0 0 0 2 7 (114965182942012) true = box14882_10_gram0_right := by decide +kernel

private theorem box14882_10_gram1_run : box14882_10_gram0_left.bind (run row14882Orientation.signs 0 0x0) = box14882_10_gram0_left :=
  run_from_zero row14882Orientation.signs 0 box14882_10_gram0_left

private def box14882_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_10_gram0_left 0 0 2 3 (89150401939056) false).map Grid.toRows)
private def box14882_10_gram1_left : Option (Grid 12) := box14882_10_gram1_leftRows.map Grid.ofRows
private theorem box14882_10_gram1_left_eq : splitChild? row14882Orientation.signs box14882_10_gram0_left 0 0 2 3 (89150401939056) false = box14882_10_gram1_left := by decide +kernel

private def box14882_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_10_gram0_left 0 0 2 3 (89150401939056) true).map Grid.toRows)
private def box14882_10_gram1_right : Option (Grid 12) := box14882_10_gram1_rightRows.map Grid.ofRows
private theorem box14882_10_gram1_right_eq : splitChild? row14882Orientation.signs box14882_10_gram0_left 0 0 2 3 (89150401939056) true = box14882_10_gram1_right := by decide +kernel

private theorem box14882_10_gram2_run : box14882_10_gram1_left.bind (run row14882Orientation.signs 0 0x0) = box14882_10_gram1_left :=
  run_from_zero row14882Orientation.signs 0 box14882_10_gram1_left

private def box14882_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_10_gram1_left 0 0 2 7 (69685450903131) false).map Grid.toRows)
private def box14882_10_gram2_left : Option (Grid 12) := box14882_10_gram2_leftRows.map Grid.ofRows
private theorem box14882_10_gram2_left_eq : splitChild? row14882Orientation.signs box14882_10_gram1_left 0 0 2 7 (69685450903131) false = box14882_10_gram2_left := by decide +kernel

private def box14882_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_10_gram1_left 0 0 2 7 (69685450903131) true).map Grid.toRows)
private def box14882_10_gram2_right : Option (Grid 12) := box14882_10_gram2_rightRows.map Grid.ofRows
private theorem box14882_10_gram2_right_eq : splitChild? row14882Orientation.signs box14882_10_gram1_left 0 0 2 7 (69685450903131) true = box14882_10_gram2_right := by decide +kernel

private theorem box14882_10_gram3_run : box14882_10_gram2_left.bind (run row14882Orientation.signs 0 0x0) = box14882_10_gram2_left :=
  run_from_zero row14882Orientation.signs 0 box14882_10_gram2_left

private def box14882_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_10_gram2_left 0 0 2 3 (56778060401653) false).map Grid.toRows)
private def box14882_10_gram3_left : Option (Grid 12) := box14882_10_gram3_leftRows.map Grid.ofRows
private theorem box14882_10_gram3_left_eq : splitChild? row14882Orientation.signs box14882_10_gram2_left 0 0 2 3 (56778060401653) false = box14882_10_gram3_left := by decide +kernel

private def box14882_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_10_gram2_left 0 0 2 3 (56778060401653) true).map Grid.toRows)
private def box14882_10_gram3_right : Option (Grid 12) := box14882_10_gram3_rightRows.map Grid.ofRows
private theorem box14882_10_gram3_right_eq : splitChild? row14882Orientation.signs box14882_10_gram2_left 0 0 2 3 (56778060401653) true = box14882_10_gram3_right := by decide +kernel

private def box14882_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_10_gram3_left.bind (run row14882Orientation.signs 18 0xb8328265658282656582826565828265658282656582865292738273b253b87282712130))).map Grid.toRows)
private def box14882_10_gram4_run0 : Option (Grid 12) := box14882_10_gram4_run0Rows.map Grid.ofRows
private theorem box14882_10_gram4_run0_eq : (box14882_10_gram3_left.bind (run row14882Orientation.signs 18 0xb8328265658282656582826565828265658282656582865292738273b253b87282712130)) = box14882_10_gram4_run0 := by decide +kernel

private theorem box14882_10_gram4_run : box14882_10_gram3_left.bind (run row14882Orientation.signs 18 0xb8328265658282656582826565828265658282656582865292738273b253b87282712130) = box14882_10_gram4_run0 :=
  box14882_10_gram4_run0_eq

private def box14882_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_10_gram4_run0 0 0 2 7 (47045584883690) false).map Grid.toRows)
private def box14882_10_gram4_left : Option (Grid 12) := box14882_10_gram4_leftRows.map Grid.ofRows
private theorem box14882_10_gram4_left_eq : splitChild? row14882Orientation.signs box14882_10_gram4_run0 0 0 2 7 (47045584883690) false = box14882_10_gram4_left := by decide +kernel

private def box14882_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_10_gram4_run0 0 0 2 7 (47045584883690) true).map Grid.toRows)
private def box14882_10_gram4_right : Option (Grid 12) := box14882_10_gram4_rightRows.map Grid.ofRows
private theorem box14882_10_gram4_right_eq : splitChild? row14882Orientation.signs box14882_10_gram4_run0 0 0 2 7 (47045584883690) true = box14882_10_gram4_right := by decide +kernel

private def box14882_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_10_gram4_left.bind (run row14882Orientation.signs 32 0xa17661a5a1b4b1a4ba92a792a59295826582718261825182b972b1728172a162865261527132513272818271923121303210329892872187a786a586a286b28582658193658291726172865271322180b897b9879287218782738073b972b8727032))).map Grid.toRows)
private def box14882_10_gram5_run0 : Option (Grid 12) := box14882_10_gram5_run0Rows.map Grid.ofRows
private theorem box14882_10_gram5_run0_eq : (box14882_10_gram4_left.bind (run row14882Orientation.signs 32 0xa17661a5a1b4b1a4ba92a792a59295826582718261825182b972b1728172a162865261527132513272818271923121303210329892872187a786a586a286b28582658193658291726172865271322180b897b9879287218782738073b972b8727032)) = box14882_10_gram5_run0 := by decide +kernel

private def box14882_10_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_10_gram5_run0.bind (run row14882Orientation.signs 17 0xa17661a5a1b4b1a4ba92a792a59295826582718261825182b972b1728172a1628652))).map Grid.toRows)
private def box14882_10_gram5_run32 : Option (Grid 12) := box14882_10_gram5_run32Rows.map Grid.ofRows
private theorem box14882_10_gram5_run32_eq : (box14882_10_gram5_run0.bind (run row14882Orientation.signs 17 0xa17661a5a1b4b1a4ba92a792a59295826582718261825182b972b1728172a1628652)) = box14882_10_gram5_run32 := by decide +kernel

private theorem box14882_10_gram5_run : box14882_10_gram4_left.bind (run row14882Orientation.signs 49 0xa17661a5a1b4b1a4ba92a792a59295826582718261825182b972b1728172a162865261527132513272818271923121303210329892872187a786a586a286b28582658193658291726172865271322180b897b9879287218782738073b972b8727032) = box14882_10_gram5_run32 :=
  run_from_eq row14882Orientation.signs 32 17 0xa17661a5a1b4b1a4ba92a792a59295826582718261825182b972b1728172a162865261527132513272818271923121303210329892872187a786a586a286b28582658193658291726172865271322180b897b9879287218782738073b972b8727032 box14882_10_gram5_run0_eq (box14882_10_gram5_run32_eq)

def box14882_10_gram5 : Tree 12 := .close 49 0xa17661a5a1b4b1a4ba92a792a59295826582718261825182b972b1728172a162865261527132513272818271923121303210329892872187a786a586a286b28582658193658291726172865271322180b897b9879287218782738073b972b8727032
private theorem box14882_10_gram5_checked : box14882_10_gram5.checkToFrom row14882Orientation.signs (fun _ => false) box14882_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box14882_10_gram5_run (by decide +kernel)

private def box14882_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_10_gram4_right.bind (run row14882Orientation.signs 5 0x82656532637260727032))).map Grid.toRows)
private def box14882_10_gram6_run0 : Option (Grid 12) := box14882_10_gram6_run0Rows.map Grid.ofRows
private theorem box14882_10_gram6_run0_eq : (box14882_10_gram4_right.bind (run row14882Orientation.signs 5 0x82656532637260727032)) = box14882_10_gram6_run0 := by decide +kernel

private theorem box14882_10_gram6_run : box14882_10_gram4_right.bind (run row14882Orientation.signs 5 0x82656532637260727032) = box14882_10_gram6_run0 :=
  box14882_10_gram6_run0_eq

private def box14882_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_10_gram6_run0 0 0 2 3 (40591889632951) false).map Grid.toRows)
private def box14882_10_gram6_left : Option (Grid 12) := box14882_10_gram6_leftRows.map Grid.ofRows
private theorem box14882_10_gram6_left_eq : splitChild? row14882Orientation.signs box14882_10_gram6_run0 0 0 2 3 (40591889632951) false = box14882_10_gram6_left := by decide +kernel

private def box14882_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_10_gram6_run0 0 0 2 3 (40591889632951) true).map Grid.toRows)
private def box14882_10_gram6_right : Option (Grid 12) := box14882_10_gram6_rightRows.map Grid.ofRows
private theorem box14882_10_gram6_right_eq : splitChild? row14882Orientation.signs box14882_10_gram6_run0 0 0 2 3 (40591889632951) true = box14882_10_gram6_right := by decide +kernel

private def box14882_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_10_gram6_left.bind (run row14882Orientation.signs 32 0xa893a362a861a261618086a961a8a398a286a186a1b4b132a861a890a180b285a1b4ba92b972b372a062b832b132a281a081a861a890b2858265a1b4ba92a892b972b372a062b8326532b132a281a081a861b897b285a1b4ba92a8925382b972b372b132b897b2858265b972b37265326180b897a286b2535382b9729672b372a0628652a286b285826592738273807363726172b832653270322130))).map Grid.toRows)
private def box14882_10_gram7_run0 : Option (Grid 12) := box14882_10_gram7_run0Rows.map Grid.ofRows
private theorem box14882_10_gram7_run0_eq : (box14882_10_gram6_left.bind (run row14882Orientation.signs 32 0xa893a362a861a261618086a961a8a398a286a186a1b4b132a861a890a180b285a1b4ba92b972b372a062b832b132a281a081a861a890b2858265a1b4ba92a892b972b372a062b8326532b132a281a081a861b897b285a1b4ba92a8925382b972b372b132b897b2858265b972b37265326180b897a286b2535382b9729672b372a0628652a286b285826592738273807363726172b832653270322130)) = box14882_10_gram7_run0 := by decide +kernel

private def box14882_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_10_gram7_run0.bind (run row14882Orientation.signs 32 0xa893a362a861a261618086a961a8a398a286a186a1b4b132a861a890a180b285a1b4ba92b972b372a062b832b132a281a081a861a890b2858265a1b4ba92a892b972b372a062b8326532b132a281a081a861b897b285a1b4ba92a892))).map Grid.toRows)
private def box14882_10_gram7_run32 : Option (Grid 12) := box14882_10_gram7_run32Rows.map Grid.ofRows
private theorem box14882_10_gram7_run32_eq : (box14882_10_gram7_run0.bind (run row14882Orientation.signs 32 0xa893a362a861a261618086a961a8a398a286a186a1b4b132a861a890a180b285a1b4ba92b972b372a062b832b132a281a081a861a890b2858265a1b4ba92a892b972b372a062b8326532b132a281a081a861b897b285a1b4ba92a892)) = box14882_10_gram7_run32 := by decide +kernel

private def box14882_10_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_10_gram7_run32.bind (run row14882Orientation.signs 14 0xa893a362a861a261618086a961a8a398a286a186a1b4b132a861a890))).map Grid.toRows)
private def box14882_10_gram7_run64 : Option (Grid 12) := box14882_10_gram7_run64Rows.map Grid.ofRows
private theorem box14882_10_gram7_run64_eq : (box14882_10_gram7_run32.bind (run row14882Orientation.signs 14 0xa893a362a861a261618086a961a8a398a286a186a1b4b132a861a890)) = box14882_10_gram7_run64 := by decide +kernel

private theorem box14882_10_gram7_run : box14882_10_gram6_left.bind (run row14882Orientation.signs 78 0xa893a362a861a261618086a961a8a398a286a186a1b4b132a861a890a180b285a1b4ba92b972b372a062b832b132a281a081a861a890b2858265a1b4ba92a892b972b372a062b8326532b132a281a081a861b897b285a1b4ba92a8925382b972b372b132b897b2858265b972b37265326180b897a286b2535382b9729672b372a0628652a286b285826592738273807363726172b832653270322130) = box14882_10_gram7_run64 :=
  run_from_eq row14882Orientation.signs 32 46 0xa893a362a861a261618086a961a8a398a286a186a1b4b132a861a890a180b285a1b4ba92b972b372a062b832b132a281a081a861a890b2858265a1b4ba92a892b972b372a062b8326532b132a281a081a861b897b285a1b4ba92a8925382b972b372b132b897b2858265b972b37265326180b897a286b2535382b9729672b372a0628652a286b285826592738273807363726172b832653270322130 box14882_10_gram7_run0_eq (run_from_eq row14882Orientation.signs 32 14 0xa893a362a861a261618086a961a8a398a286a186a1b4b132a861a890a180b285a1b4ba92b972b372a062b832b132a281a081a861a890b2858265a1b4ba92a892b972b372a062b8326532b132a281a081a861b897b285a1b4ba92a892 box14882_10_gram7_run32_eq (box14882_10_gram7_run64_eq))

def box14882_10_gram7 : Tree 12 := .close 78 0xa893a362a861a261618086a961a8a398a286a186a1b4b132a861a890a180b285a1b4ba92b972b372a062b832b132a281a081a861a890b2858265a1b4ba92a892b972b372a062b8326532b132a281a081a861b897b285a1b4ba92a8925382b972b372b132b897b2858265b972b37265326180b897a286b2535382b9729672b372a0628652a286b285826592738273807363726172b832653270322130
private theorem box14882_10_gram7_checked : box14882_10_gram7.checkToFrom row14882Orientation.signs (fun _ => false) box14882_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box14882_10_gram7_run (by decide +kernel)

private def box14882_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_10_gram6_right.bind (run row14882Orientation.signs 30 0x21a6a296a286a1b4ba92b9729672b1726172a162865271329271827161807230a286b285927382739173817321738073b87271327032603272302130))).map Grid.toRows)
private def box14882_10_gram8_run0 : Option (Grid 12) := box14882_10_gram8_run0Rows.map Grid.ofRows
private theorem box14882_10_gram8_run0_eq : (box14882_10_gram6_right.bind (run row14882Orientation.signs 30 0x21a6a296a286a1b4ba92b9729672b1726172a162865271329271827161807230a286b285927382739173817321738073b87271327032603272302130)) = box14882_10_gram8_run0 := by decide +kernel

private theorem box14882_10_gram8_run : box14882_10_gram6_right.bind (run row14882Orientation.signs 30 0x21a6a296a286a1b4ba92b9729672b1726172a162865271329271827161807230a286b285927382739173817321738073b87271327032603272302130) = box14882_10_gram8_run0 :=
  box14882_10_gram8_run0_eq

def box14882_10_gram8 : Tree 12 := .close 30 0x21a6a296a286a1b4ba92b9729672b1726172a162865271329271827161807230a286b285927382739173817321738073b87271327032603272302130
private theorem box14882_10_gram8_checked : box14882_10_gram8.checkToFrom row14882Orientation.signs (fun _ => false) box14882_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box14882_10_gram8_run (by decide +kernel)

def box14882_10_gram6 : Tree 12 := .split 5 0x82656532637260727032 2 3 (40591889632951) box14882_10_gram7 box14882_10_gram8
private theorem box14882_10_gram6_checked : box14882_10_gram6.checkToFrom row14882Orientation.signs (fun _ => false) box14882_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box14882_10_gram6_run box14882_10_gram6_left_eq box14882_10_gram6_right_eq box14882_10_gram7_checked box14882_10_gram8_checked

def box14882_10_gram4 : Tree 12 := .split 18 0xb8328265658282656582826565828265658282656582865292738273b253b87282712130 2 7 (47045584883690) box14882_10_gram5 box14882_10_gram6
private theorem box14882_10_gram4_checked : box14882_10_gram4.checkToFrom row14882Orientation.signs (fun _ => false) box14882_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box14882_10_gram4_run box14882_10_gram4_left_eq box14882_10_gram4_right_eq box14882_10_gram5_checked box14882_10_gram6_checked

private def box14882_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_10_gram3_right.bind (run row14882Orientation.signs 1 0x7230))).map Grid.toRows)
private def box14882_10_gram9_run0 : Option (Grid 12) := box14882_10_gram9_run0Rows.map Grid.ofRows
private theorem box14882_10_gram9_run0_eq : (box14882_10_gram3_right.bind (run row14882Orientation.signs 1 0x7230)) = box14882_10_gram9_run0 := by decide +kernel

private theorem box14882_10_gram9_run : box14882_10_gram3_right.bind (run row14882Orientation.signs 1 0x7230) = box14882_10_gram9_run0 :=
  box14882_10_gram9_run0_eq

def box14882_10_gram9 : Tree 12 := .close 1 0x7230
private theorem box14882_10_gram9_checked : box14882_10_gram9.checkToFrom row14882Orientation.signs (fun _ => false) box14882_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box14882_10_gram9_run (by decide +kernel)

def box14882_10_gram3 : Tree 12 := .split 0 0x0 2 3 (56778060401653) box14882_10_gram4 box14882_10_gram9
private theorem box14882_10_gram3_checked : box14882_10_gram3.checkToFrom row14882Orientation.signs (fun _ => false) box14882_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box14882_10_gram3_run box14882_10_gram3_left_eq box14882_10_gram3_right_eq box14882_10_gram4_checked box14882_10_gram9_checked

private theorem box14882_10_gram10_run : box14882_10_gram2_right.bind (run row14882Orientation.signs 0 0x0) = box14882_10_gram2_right :=
  run_from_zero row14882Orientation.signs 0 box14882_10_gram2_right

private def box14882_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_10_gram2_right 0 0 2 3 (56778060401653) false).map Grid.toRows)
private def box14882_10_gram10_left : Option (Grid 12) := box14882_10_gram10_leftRows.map Grid.ofRows
private theorem box14882_10_gram10_left_eq : splitChild? row14882Orientation.signs box14882_10_gram2_right 0 0 2 3 (56778060401653) false = box14882_10_gram10_left := by decide +kernel

private def box14882_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_10_gram2_right 0 0 2 3 (56778060401653) true).map Grid.toRows)
private def box14882_10_gram10_right : Option (Grid 12) := box14882_10_gram10_rightRows.map Grid.ofRows
private theorem box14882_10_gram10_right_eq : splitChild? row14882Orientation.signs box14882_10_gram2_right 0 0 2 3 (56778060401653) true = box14882_10_gram10_right := by decide +kernel

private def box14882_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_10_gram10_left.bind (run row14882Orientation.signs 6 0xb987b897b972b87292738273))).map Grid.toRows)
private def box14882_10_gram11_run0 : Option (Grid 12) := box14882_10_gram11_run0Rows.map Grid.ofRows
private theorem box14882_10_gram11_run0_eq : (box14882_10_gram10_left.bind (run row14882Orientation.signs 6 0xb987b897b972b87292738273)) = box14882_10_gram11_run0 := by decide +kernel

private theorem box14882_10_gram11_run : box14882_10_gram10_left.bind (run row14882Orientation.signs 6 0xb987b897b972b87292738273) = box14882_10_gram11_run0 :=
  box14882_10_gram11_run0_eq

private def box14882_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_10_gram11_run0 0 0 2 7 (92325316922571) false).map Grid.toRows)
private def box14882_10_gram11_left : Option (Grid 12) := box14882_10_gram11_leftRows.map Grid.ofRows
private theorem box14882_10_gram11_left_eq : splitChild? row14882Orientation.signs box14882_10_gram11_run0 0 0 2 7 (92325316922571) false = box14882_10_gram11_left := by decide +kernel

private def box14882_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_10_gram11_run0 0 0 2 7 (92325316922571) true).map Grid.toRows)
private def box14882_10_gram11_right : Option (Grid 12) := box14882_10_gram11_rightRows.map Grid.ofRows
private theorem box14882_10_gram11_right_eq : splitChild? row14882Orientation.signs box14882_10_gram11_run0 0 0 2 7 (92325316922571) true = box14882_10_gram11_right := by decide +kernel

private def box14882_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_10_gram11_left.bind (run row14882Orientation.signs 7 0xb897b972b2859273827363726072))).map Grid.toRows)
private def box14882_10_gram12_run0 : Option (Grid 12) := box14882_10_gram12_run0Rows.map Grid.ofRows
private theorem box14882_10_gram12_run0_eq : (box14882_10_gram11_left.bind (run row14882Orientation.signs 7 0xb897b972b2859273827363726072)) = box14882_10_gram12_run0 := by decide +kernel

private theorem box14882_10_gram12_run : box14882_10_gram11_left.bind (run row14882Orientation.signs 7 0xb897b972b2859273827363726072) = box14882_10_gram12_run0 :=
  box14882_10_gram12_run0_eq

private def box14882_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_10_gram12_run0 0 0 2 3 (40591889632951) false).map Grid.toRows)
private def box14882_10_gram12_left : Option (Grid 12) := box14882_10_gram12_leftRows.map Grid.ofRows
private theorem box14882_10_gram12_left_eq : splitChild? row14882Orientation.signs box14882_10_gram12_run0 0 0 2 3 (40591889632951) false = box14882_10_gram12_left := by decide +kernel

private def box14882_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_10_gram12_run0 0 0 2 3 (40591889632951) true).map Grid.toRows)
private def box14882_10_gram12_right : Option (Grid 12) := box14882_10_gram12_rightRows.map Grid.ofRows
private theorem box14882_10_gram12_right_eq : splitChild? row14882Orientation.signs box14882_10_gram12_run0 0 0 2 3 (40591889632951) true = box14882_10_gram12_right := by decide +kernel

private def box14882_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_10_gram12_left.bind (run row14882Orientation.signs 11 0xb13286b7a286b285b632b897b97292738273b2532130))).map Grid.toRows)
private def box14882_10_gram13_run0 : Option (Grid 12) := box14882_10_gram13_run0Rows.map Grid.ofRows
private theorem box14882_10_gram13_run0_eq : (box14882_10_gram12_left.bind (run row14882Orientation.signs 11 0xb13286b7a286b285b632b897b97292738273b2532130)) = box14882_10_gram13_run0 := by decide +kernel

private theorem box14882_10_gram13_run : box14882_10_gram12_left.bind (run row14882Orientation.signs 11 0xb13286b7a286b285b632b897b97292738273b2532130) = box14882_10_gram13_run0 :=
  box14882_10_gram13_run0_eq

private def box14882_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_10_gram13_run0 0 0 2 7 (81005383912851) false).map Grid.toRows)
private def box14882_10_gram13_left : Option (Grid 12) := box14882_10_gram13_leftRows.map Grid.ofRows
private theorem box14882_10_gram13_left_eq : splitChild? row14882Orientation.signs box14882_10_gram13_run0 0 0 2 7 (81005383912851) false = box14882_10_gram13_left := by decide +kernel

private def box14882_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_10_gram13_run0 0 0 2 7 (81005383912851) true).map Grid.toRows)
private def box14882_10_gram13_right : Option (Grid 12) := box14882_10_gram13_rightRows.map Grid.ofRows
private theorem box14882_10_gram13_right_eq : splitChild? row14882Orientation.signs box14882_10_gram13_run0 0 0 2 7 (81005383912851) true = box14882_10_gram13_right := by decide +kernel

private def box14882_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_10_gram13_left.bind (run row14882Orientation.signs 18 0xa193a362a271a721a296a1b4ba92b9729672a762a296a286b28596839673927382736372))).map Grid.toRows)
private def box14882_10_gram14_run0 : Option (Grid 12) := box14882_10_gram14_run0Rows.map Grid.ofRows
private theorem box14882_10_gram14_run0_eq : (box14882_10_gram13_left.bind (run row14882Orientation.signs 18 0xa193a362a271a721a296a1b4ba92b9729672a762a296a286b28596839673927382736372)) = box14882_10_gram14_run0 := by decide +kernel

private theorem box14882_10_gram14_run : box14882_10_gram13_left.bind (run row14882Orientation.signs 18 0xa193a362a271a721a296a1b4ba92b9729672a762a296a286b28596839673927382736372) = box14882_10_gram14_run0 :=
  box14882_10_gram14_run0_eq

def box14882_10_gram14 : Tree 12 := .close 18 0xa193a362a271a721a296a1b4ba92b9729672a762a296a286b28596839673927382736372
private theorem box14882_10_gram14_checked : box14882_10_gram14.checkToFrom row14882Orientation.signs (fun _ => false) box14882_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box14882_10_gram14_run (by decide +kernel)

private def box14882_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_10_gram13_right.bind (run row14882Orientation.signs 12 0xa193a362a281a1b4ba92a892b972a2969683927382736372))).map Grid.toRows)
private def box14882_10_gram15_run0 : Option (Grid 12) := box14882_10_gram15_run0Rows.map Grid.ofRows
private theorem box14882_10_gram15_run0_eq : (box14882_10_gram13_right.bind (run row14882Orientation.signs 12 0xa193a362a281a1b4ba92a892b972a2969683927382736372)) = box14882_10_gram15_run0 := by decide +kernel

private theorem box14882_10_gram15_run : box14882_10_gram13_right.bind (run row14882Orientation.signs 12 0xa193a362a281a1b4ba92a892b972a2969683927382736372) = box14882_10_gram15_run0 :=
  box14882_10_gram15_run0_eq

def box14882_10_gram15 : Tree 12 := .close 12 0xa193a362a281a1b4ba92a892b972a2969683927382736372
private theorem box14882_10_gram15_checked : box14882_10_gram15.checkToFrom row14882Orientation.signs (fun _ => false) box14882_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box14882_10_gram15_run (by decide +kernel)

def box14882_10_gram13 : Tree 12 := .split 11 0xb13286b7a286b285b632b897b97292738273b2532130 2 7 (81005383912851) box14882_10_gram14 box14882_10_gram15
private theorem box14882_10_gram13_checked : box14882_10_gram13.checkToFrom row14882Orientation.signs (fun _ => false) box14882_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box14882_10_gram13_run box14882_10_gram13_left_eq box14882_10_gram13_right_eq box14882_10_gram14_checked box14882_10_gram15_checked

private def box14882_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_10_gram12_right.bind (run row14882Orientation.signs 32 0xa186a1b461a4a193a362b1326481a28184b0ba90a89084906480a180a086b285a1b4843242b140b194b084b042b0ba90a890618086b7b897b097b187a0868193a892b972a062b632b132b032603240b1913086b7b097b187a286b28592738273907380736372b632b1327032b0212130))).map Grid.toRows)
private def box14882_10_gram16_run0 : Option (Grid 12) := box14882_10_gram16_run0Rows.map Grid.ofRows
private theorem box14882_10_gram16_run0_eq : (box14882_10_gram12_right.bind (run row14882Orientation.signs 32 0xa186a1b461a4a193a362b1326481a28184b0ba90a89084906480a180a086b285a1b4843242b140b194b084b042b0ba90a890618086b7b897b097b187a0868193a892b972a062b632b132b032603240b1913086b7b097b187a286b28592738273907380736372b632b1327032b0212130)) = box14882_10_gram16_run0 := by decide +kernel

private def box14882_10_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_10_gram16_run0.bind (run row14882Orientation.signs 24 0xa186a1b461a4a193a362b1326481a28184b0ba90a89084906480a180a086b285a1b4843242b140b194b084b042b0ba90))).map Grid.toRows)
private def box14882_10_gram16_run32 : Option (Grid 12) := box14882_10_gram16_run32Rows.map Grid.ofRows
private theorem box14882_10_gram16_run32_eq : (box14882_10_gram16_run0.bind (run row14882Orientation.signs 24 0xa186a1b461a4a193a362b1326481a28184b0ba90a89084906480a180a086b285a1b4843242b140b194b084b042b0ba90)) = box14882_10_gram16_run32 := by decide +kernel

private theorem box14882_10_gram16_run : box14882_10_gram12_right.bind (run row14882Orientation.signs 56 0xa186a1b461a4a193a362b1326481a28184b0ba90a89084906480a180a086b285a1b4843242b140b194b084b042b0ba90a890618086b7b897b097b187a0868193a892b972a062b632b132b032603240b1913086b7b097b187a286b28592738273907380736372b632b1327032b0212130) = box14882_10_gram16_run32 :=
  run_from_eq row14882Orientation.signs 32 24 0xa186a1b461a4a193a362b1326481a28184b0ba90a89084906480a180a086b285a1b4843242b140b194b084b042b0ba90a890618086b7b897b097b187a0868193a892b972a062b632b132b032603240b1913086b7b097b187a286b28592738273907380736372b632b1327032b0212130 box14882_10_gram16_run0_eq (box14882_10_gram16_run32_eq)

def box14882_10_gram16 : Tree 12 := .close 56 0xa186a1b461a4a193a362b1326481a28184b0ba90a89084906480a180a086b285a1b4843242b140b194b084b042b0ba90a890618086b7b897b097b187a0868193a892b972a062b632b132b032603240b1913086b7b097b187a286b28592738273907380736372b632b1327032b0212130
private theorem box14882_10_gram16_checked : box14882_10_gram16.checkToFrom row14882Orientation.signs (fun _ => false) box14882_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box14882_10_gram16_run (by decide +kernel)

def box14882_10_gram12 : Tree 12 := .split 7 0xb897b972b2859273827363726072 2 3 (40591889632951) box14882_10_gram13 box14882_10_gram16
private theorem box14882_10_gram12_checked : box14882_10_gram12.checkToFrom row14882Orientation.signs (fun _ => false) box14882_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box14882_10_gram12_run box14882_10_gram12_left_eq box14882_10_gram12_right_eq box14882_10_gram13_checked box14882_10_gram16_checked

private def box14882_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_10_gram11_right.bind (run row14882Orientation.signs 8 0xb285b897b972b37292738273b2536372))).map Grid.toRows)
private def box14882_10_gram17_run0 : Option (Grid 12) := box14882_10_gram17_run0Rows.map Grid.ofRows
private theorem box14882_10_gram17_run0_eq : (box14882_10_gram11_right.bind (run row14882Orientation.signs 8 0xb285b897b972b37292738273b2536372)) = box14882_10_gram17_run0 := by decide +kernel

private theorem box14882_10_gram17_run : box14882_10_gram11_right.bind (run row14882Orientation.signs 8 0xb285b897b972b37292738273b2536372) = box14882_10_gram17_run0 :=
  box14882_10_gram17_run0_eq

private def box14882_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_10_gram17_run0 0 0 2 3 (40591889632951) false).map Grid.toRows)
private def box14882_10_gram17_left : Option (Grid 12) := box14882_10_gram17_leftRows.map Grid.ofRows
private theorem box14882_10_gram17_left_eq : splitChild? row14882Orientation.signs box14882_10_gram17_run0 0 0 2 3 (40591889632951) false = box14882_10_gram17_left := by decide +kernel

private def box14882_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_10_gram17_run0 0 0 2 3 (40591889632951) true).map Grid.toRows)
private def box14882_10_gram17_right : Option (Grid 12) := box14882_10_gram17_rightRows.map Grid.ofRows
private theorem box14882_10_gram17_right_eq : splitChild? row14882Orientation.signs box14882_10_gram17_run0 0 0 2 3 (40591889632951) true = box14882_10_gram17_right := by decide +kernel

private def box14882_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_10_gram17_left.bind (run row14882Orientation.signs 29 0xa193a362a281a896a296a1b4ba92b13296b7a296a28692b3b253b63296b786b75386b972b372b632653286b7b27392738273b3726372b6322130))).map Grid.toRows)
private def box14882_10_gram18_run0 : Option (Grid 12) := box14882_10_gram18_run0Rows.map Grid.ofRows
private theorem box14882_10_gram18_run0_eq : (box14882_10_gram17_left.bind (run row14882Orientation.signs 29 0xa193a362a281a896a296a1b4ba92b13296b7a296a28692b3b253b63296b786b75386b972b372b632653286b7b27392738273b3726372b6322130)) = box14882_10_gram18_run0 := by decide +kernel

private theorem box14882_10_gram18_run : box14882_10_gram17_left.bind (run row14882Orientation.signs 29 0xa193a362a281a896a296a1b4ba92b13296b7a296a28692b3b253b63296b786b75386b972b372b632653286b7b27392738273b3726372b6322130) = box14882_10_gram18_run0 :=
  box14882_10_gram18_run0_eq

def box14882_10_gram18 : Tree 12 := .close 29 0xa193a362a281a896a296a1b4ba92b13296b7a296a28692b3b253b63296b786b75386b972b372b632653286b7b27392738273b3726372b6322130
private theorem box14882_10_gram18_checked : box14882_10_gram18.checkToFrom row14882Orientation.signs (fun _ => false) box14882_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box14882_10_gram18_run (by decide +kernel)

private def box14882_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_10_gram17_right.bind (run row14882Orientation.signs 32 0xb1a4ba93a193a362a281a890a896a1b49683a041ba90a062b132603240b196b786b7b097b187a286a086b28582739173907380736372b6327132703260322130))).map Grid.toRows)
private def box14882_10_gram19_run0 : Option (Grid 12) := box14882_10_gram19_run0Rows.map Grid.ofRows
private theorem box14882_10_gram19_run0_eq : (box14882_10_gram17_right.bind (run row14882Orientation.signs 32 0xb1a4ba93a193a362a281a890a896a1b49683a041ba90a062b132603240b196b786b7b097b187a286a086b28582739173907380736372b6327132703260322130)) = box14882_10_gram19_run0 := by decide +kernel

private theorem box14882_10_gram19_run : box14882_10_gram17_right.bind (run row14882Orientation.signs 32 0xb1a4ba93a193a362a281a890a896a1b49683a041ba90a062b132603240b196b786b7b097b187a286a086b28582739173907380736372b6327132703260322130) = box14882_10_gram19_run0 :=
  box14882_10_gram19_run0_eq

def box14882_10_gram19 : Tree 12 := .close 32 0xb1a4ba93a193a362a281a890a896a1b49683a041ba90a062b132603240b196b786b7b097b187a286a086b28582739173907380736372b6327132703260322130
private theorem box14882_10_gram19_checked : box14882_10_gram19.checkToFrom row14882Orientation.signs (fun _ => false) box14882_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box14882_10_gram19_run (by decide +kernel)

def box14882_10_gram17 : Tree 12 := .split 8 0xb285b897b972b37292738273b2536372 2 3 (40591889632951) box14882_10_gram18 box14882_10_gram19
private theorem box14882_10_gram17_checked : box14882_10_gram17.checkToFrom row14882Orientation.signs (fun _ => false) box14882_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box14882_10_gram17_run box14882_10_gram17_left_eq box14882_10_gram17_right_eq box14882_10_gram18_checked box14882_10_gram19_checked

def box14882_10_gram11 : Tree 12 := .split 6 0xb987b897b972b87292738273 2 7 (92325316922571) box14882_10_gram12 box14882_10_gram17
private theorem box14882_10_gram11_checked : box14882_10_gram11.checkToFrom row14882Orientation.signs (fun _ => false) box14882_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box14882_10_gram11_run box14882_10_gram11_left_eq box14882_10_gram11_right_eq box14882_10_gram12_checked box14882_10_gram17_checked

private def box14882_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_10_gram10_right.bind (run row14882Orientation.signs 32 0x8640841064a940a994a696a4a062a281408194b084b0a8906480a1b4a0b4408184b0ba908490a04194b0a892a062b03240b1b897b097b187a286b2858193b9729672b032927182719130713084b7b897b297b0979273827390738073b9726072b03270327230b8727032927182712130))).map Grid.toRows)
private def box14882_10_gram20_run0 : Option (Grid 12) := box14882_10_gram20_run0Rows.map Grid.ofRows
private theorem box14882_10_gram20_run0_eq : (box14882_10_gram10_right.bind (run row14882Orientation.signs 32 0x8640841064a940a994a696a4a062a281408194b084b0a8906480a1b4a0b4408184b0ba908490a04194b0a892a062b03240b1b897b097b187a286b2858193b9729672b032927182719130713084b7b897b297b0979273827390738073b9726072b03270327230b8727032927182712130)) = box14882_10_gram20_run0 := by decide +kernel

private def box14882_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_10_gram20_run0.bind (run row14882Orientation.signs 24 0x8640841064a940a994a696a4a062a281408194b084b0a8906480a1b4a0b4408184b0ba908490a04194b0a892a062b032))).map Grid.toRows)
private def box14882_10_gram20_run32 : Option (Grid 12) := box14882_10_gram20_run32Rows.map Grid.ofRows
private theorem box14882_10_gram20_run32_eq : (box14882_10_gram20_run0.bind (run row14882Orientation.signs 24 0x8640841064a940a994a696a4a062a281408194b084b0a8906480a1b4a0b4408184b0ba908490a04194b0a892a062b032)) = box14882_10_gram20_run32 := by decide +kernel

private theorem box14882_10_gram20_run : box14882_10_gram10_right.bind (run row14882Orientation.signs 56 0x8640841064a940a994a696a4a062a281408194b084b0a8906480a1b4a0b4408184b0ba908490a04194b0a892a062b03240b1b897b097b187a286b2858193b9729672b032927182719130713084b7b897b297b0979273827390738073b9726072b03270327230b8727032927182712130) = box14882_10_gram20_run32 :=
  run_from_eq row14882Orientation.signs 32 24 0x8640841064a940a994a696a4a062a281408194b084b0a8906480a1b4a0b4408184b0ba908490a04194b0a892a062b03240b1b897b097b187a286b2858193b9729672b032927182719130713084b7b897b297b0979273827390738073b9726072b03270327230b8727032927182712130 box14882_10_gram20_run0_eq (box14882_10_gram20_run32_eq)

def box14882_10_gram20 : Tree 12 := .close 56 0x8640841064a940a994a696a4a062a281408194b084b0a8906480a1b4a0b4408184b0ba908490a04194b0a892a062b03240b1b897b097b187a286b2858193b9729672b032927182719130713084b7b897b297b0979273827390738073b9726072b03270327230b8727032927182712130
private theorem box14882_10_gram20_checked : box14882_10_gram20.checkToFrom row14882Orientation.signs (fun _ => false) box14882_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box14882_10_gram20_run (by decide +kernel)

def box14882_10_gram10 : Tree 12 := .split 0 0x0 2 3 (56778060401653) box14882_10_gram11 box14882_10_gram20
private theorem box14882_10_gram10_checked : box14882_10_gram10.checkToFrom row14882Orientation.signs (fun _ => false) box14882_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box14882_10_gram10_run box14882_10_gram10_left_eq box14882_10_gram10_right_eq box14882_10_gram11_checked box14882_10_gram20_checked

def box14882_10_gram2 : Tree 12 := .split 0 0x0 2 7 (69685450903131) box14882_10_gram3 box14882_10_gram10
private theorem box14882_10_gram2_checked : box14882_10_gram2.checkToFrom row14882Orientation.signs (fun _ => false) box14882_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box14882_10_gram2_run box14882_10_gram2_left_eq box14882_10_gram2_right_eq box14882_10_gram3_checked box14882_10_gram10_checked

private def box14882_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_10_gram1_right.bind (run row14882Orientation.signs 1 0x7230))).map Grid.toRows)
private def box14882_10_gram21_run0 : Option (Grid 12) := box14882_10_gram21_run0Rows.map Grid.ofRows
private theorem box14882_10_gram21_run0_eq : (box14882_10_gram1_right.bind (run row14882Orientation.signs 1 0x7230)) = box14882_10_gram21_run0 := by decide +kernel

private theorem box14882_10_gram21_run : box14882_10_gram1_right.bind (run row14882Orientation.signs 1 0x7230) = box14882_10_gram21_run0 :=
  box14882_10_gram21_run0_eq

def box14882_10_gram21 : Tree 12 := .close 1 0x7230
private theorem box14882_10_gram21_checked : box14882_10_gram21.checkToFrom row14882Orientation.signs (fun _ => false) box14882_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box14882_10_gram21_run (by decide +kernel)

def box14882_10_gram1 : Tree 12 := .split 0 0x0 2 3 (89150401939056) box14882_10_gram2 box14882_10_gram21
private theorem box14882_10_gram1_checked : box14882_10_gram1.checkToFrom row14882Orientation.signs (fun _ => false) box14882_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box14882_10_gram1_run box14882_10_gram1_left_eq box14882_10_gram1_right_eq box14882_10_gram2_checked box14882_10_gram21_checked

private def box14882_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_10_gram0_right.bind (run row14882Orientation.signs 21 0x3210b29772b3213032106152513292712130321051877521213072b992b732b7b98792875187a276b872))).map Grid.toRows)
private def box14882_10_gram22_run0 : Option (Grid 12) := box14882_10_gram22_run0Rows.map Grid.ofRows
private theorem box14882_10_gram22_run0_eq : (box14882_10_gram0_right.bind (run row14882Orientation.signs 21 0x3210b29772b3213032106152513292712130321051877521213072b992b732b7b98792875187a276b872)) = box14882_10_gram22_run0 := by decide +kernel

private theorem box14882_10_gram22_run : box14882_10_gram0_right.bind (run row14882Orientation.signs 21 0x3210b29772b3213032106152513292712130321051877521213072b992b732b7b98792875187a276b872) = box14882_10_gram22_run0 :=
  box14882_10_gram22_run0_eq

private def box14882_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_10_gram22_run0 0 0 2 7 (150570294623530) false).map Grid.toRows)
private def box14882_10_gram22_left : Option (Grid 12) := box14882_10_gram22_leftRows.map Grid.ofRows
private theorem box14882_10_gram22_left_eq : splitChild? row14882Orientation.signs box14882_10_gram22_run0 0 0 2 7 (150570294623530) false = box14882_10_gram22_left := by decide +kernel

private def box14882_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_10_gram22_run0 0 0 2 7 (150570294623530) true).map Grid.toRows)
private def box14882_10_gram22_right : Option (Grid 12) := box14882_10_gram22_rightRows.map Grid.ofRows
private theorem box14882_10_gram22_right_eq : splitChild? row14882Orientation.signs box14882_10_gram22_run0 0 0 2 7 (150570294623530) true = box14882_10_gram22_right := by decide +kernel

private theorem box14882_10_gram23_run : box14882_10_gram22_left.bind (run row14882Orientation.signs 0 0x0) = box14882_10_gram22_left :=
  run_from_zero row14882Orientation.signs 0 box14882_10_gram22_left

private def box14882_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_10_gram22_left 0 0 2 3 (82369784268556) false).map Grid.toRows)
private def box14882_10_gram23_left : Option (Grid 12) := box14882_10_gram23_leftRows.map Grid.ofRows
private theorem box14882_10_gram23_left_eq : splitChild? row14882Orientation.signs box14882_10_gram22_left 0 0 2 3 (82369784268556) false = box14882_10_gram23_left := by decide +kernel

private def box14882_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_10_gram22_left 0 0 2 3 (82369784268556) true).map Grid.toRows)
private def box14882_10_gram23_right : Option (Grid 12) := box14882_10_gram23_rightRows.map Grid.ofRows
private theorem box14882_10_gram23_right_eq : splitChild? row14882Orientation.signs box14882_10_gram22_left 0 0 2 3 (82369784268556) true = box14882_10_gram23_right := by decide +kernel

private def box14882_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_10_gram23_left.bind (run row14882Orientation.signs 32 0xa761a72161a996b7a1b491b2ba92b972a1726172a762b632b132a28192b072b9b397b297a1b4ba92a892b972637292b0b032b021b397b097b972b132b297927382732130))).map Grid.toRows)
private def box14882_10_gram24_run0 : Option (Grid 12) := box14882_10_gram24_run0Rows.map Grid.ofRows
private theorem box14882_10_gram24_run0_eq : (box14882_10_gram23_left.bind (run row14882Orientation.signs 32 0xa761a72161a996b7a1b491b2ba92b972a1726172a762b632b132a28192b072b9b397b297a1b4ba92a892b972637292b0b032b021b397b097b972b132b297927382732130)) = box14882_10_gram24_run0 := by decide +kernel

private def box14882_10_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_10_gram24_run0.bind (run row14882Orientation.signs 2 0xa761a721))).map Grid.toRows)
private def box14882_10_gram24_run32 : Option (Grid 12) := box14882_10_gram24_run32Rows.map Grid.ofRows
private theorem box14882_10_gram24_run32_eq : (box14882_10_gram24_run0.bind (run row14882Orientation.signs 2 0xa761a721)) = box14882_10_gram24_run32 := by decide +kernel

private theorem box14882_10_gram24_run : box14882_10_gram23_left.bind (run row14882Orientation.signs 34 0xa761a72161a996b7a1b491b2ba92b972a1726172a762b632b132a28192b072b9b397b297a1b4ba92a892b972637292b0b032b021b397b097b972b132b297927382732130) = box14882_10_gram24_run32 :=
  run_from_eq row14882Orientation.signs 32 2 0xa761a72161a996b7a1b491b2ba92b972a1726172a762b632b132a28192b072b9b397b297a1b4ba92a892b972637292b0b032b021b397b097b972b132b297927382732130 box14882_10_gram24_run0_eq (box14882_10_gram24_run32_eq)

def box14882_10_gram24 : Tree 12 := .close 34 0xa761a72161a996b7a1b491b2ba92b972a1726172a762b632b132a28192b072b9b397b297a1b4ba92a892b972637292b0b032b021b397b097b972b132b297927382732130
private theorem box14882_10_gram24_checked : box14882_10_gram24.checkToFrom row14882Orientation.signs (fun _ => false) box14882_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box14882_10_gram24_run (by decide +kernel)

private def box14882_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_10_gram23_right.bind (run row14882Orientation.signs 9 0xb35232b0b230b097b9727032927172302130))).map Grid.toRows)
private def box14882_10_gram25_run0 : Option (Grid 12) := box14882_10_gram25_run0Rows.map Grid.ofRows
private theorem box14882_10_gram25_run0_eq : (box14882_10_gram23_right.bind (run row14882Orientation.signs 9 0xb35232b0b230b097b9727032927172302130)) = box14882_10_gram25_run0 := by decide +kernel

private theorem box14882_10_gram25_run : box14882_10_gram23_right.bind (run row14882Orientation.signs 9 0xb35232b0b230b097b9727032927172302130) = box14882_10_gram25_run0 :=
  box14882_10_gram25_run0_eq

def box14882_10_gram25 : Tree 12 := .close 9 0xb35232b0b230b097b9727032927172302130
private theorem box14882_10_gram25_checked : box14882_10_gram25.checkToFrom row14882Orientation.signs (fun _ => false) box14882_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box14882_10_gram25_run (by decide +kernel)

def box14882_10_gram23 : Tree 12 := .split 0 0x0 2 3 (82369784268556) box14882_10_gram24 box14882_10_gram25
private theorem box14882_10_gram23_checked : box14882_10_gram23.checkToFrom row14882Orientation.signs (fun _ => false) box14882_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box14882_10_gram23_run box14882_10_gram23_left_eq box14882_10_gram23_right_eq box14882_10_gram24_checked box14882_10_gram25_checked

private def box14882_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_10_gram22_right.bind (run row14882Orientation.signs 3 0x207575b3b372))).map Grid.toRows)
private def box14882_10_gram26_run0 : Option (Grid 12) := box14882_10_gram26_run0Rows.map Grid.ofRows
private theorem box14882_10_gram26_run0_eq : (box14882_10_gram22_right.bind (run row14882Orientation.signs 3 0x207575b3b372)) = box14882_10_gram26_run0 := by decide +kernel

private theorem box14882_10_gram26_run : box14882_10_gram22_right.bind (run row14882Orientation.signs 3 0x207575b3b372) = box14882_10_gram26_run0 :=
  box14882_10_gram26_run0_eq

def box14882_10_gram26 : Tree 12 := .close 3 0x207575b3b372
private theorem box14882_10_gram26_checked : box14882_10_gram26.checkToFrom row14882Orientation.signs (fun _ => false) box14882_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box14882_10_gram26_run (by decide +kernel)

def box14882_10_gram22 : Tree 12 := .split 21 0x3210b29772b3213032106152513292712130321051877521213072b992b732b7b98792875187a276b872 2 7 (150570294623530) box14882_10_gram23 box14882_10_gram26
private theorem box14882_10_gram22_checked : box14882_10_gram22.checkToFrom row14882Orientation.signs (fun _ => false) box14882_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box14882_10_gram22_run box14882_10_gram22_left_eq box14882_10_gram22_right_eq box14882_10_gram23_checked box14882_10_gram26_checked

def box14882_10_gram0 : Tree 12 := .split 5 0x928675b35183b9733210 2 7 (114965182942012) box14882_10_gram1 box14882_10_gram22
private theorem box14882_10_gram0_checked : box14882_10_gram0.checkToFrom row14882Orientation.signs (fun _ => false) box14882_10_start = true :=
  Tree.checkToFrom_split_eq box14882_10_gram0_run box14882_10_gram0_left_eq box14882_10_gram0_right_eq box14882_10_gram1_checked box14882_10_gram22_checked

def box14882_10 : CoherenceTree 12 := .box box14882_10_gram0

theorem box14882_10_checked : box14882_10.withAngles row14882Pattern row14882Orientation.signs row14882Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14882Pattern) (s := row14882Orientation.signs) (cuts := row14882Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box14882_10_gram0)
    box14882_10_start_eq box14882_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
