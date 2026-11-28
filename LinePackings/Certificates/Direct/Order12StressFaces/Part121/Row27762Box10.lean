module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27762Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27762Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27762 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27762_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27762Pattern row27762Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box27762_10_start : Option (Grid 12) := box27762_10_startRows.map Grid.ofRows
private theorem box27762_10_start_eq : (some (angleStart row27762Pattern row27762Cuts (208959985835573, 209329421742506))) = box27762_10_start := by decide +kernel

private def box27762_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_10_start.bind (run row27762Orientation.signs 9 0x618787a1328087baa9b5b1a5756452636042))).map Grid.toRows)
private def box27762_10_gram0_run0 : Option (Grid 12) := box27762_10_gram0_run0Rows.map Grid.ofRows
private theorem box27762_10_gram0_run0_eq : (box27762_10_start.bind (run row27762Orientation.signs 9 0x618787a1328087baa9b5b1a5756452636042)) = box27762_10_gram0_run0 := by decide +kernel

private theorem box27762_10_gram0_run : box27762_10_start.bind (run row27762Orientation.signs 9 0x618787a1328087baa9b5b1a5756452636042) = box27762_10_gram0_run0 :=
  box27762_10_gram0_run0_eq

private def box27762_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_10_gram0_run0 0 0 5 7 (-126587037229734) false).map Grid.toRows)
private def box27762_10_gram0_left : Option (Grid 12) := box27762_10_gram0_leftRows.map Grid.ofRows
private theorem box27762_10_gram0_left_eq : splitChild? row27762Orientation.signs box27762_10_gram0_run0 0 0 5 7 (-126587037229734) false = box27762_10_gram0_left := by decide +kernel

private def box27762_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_10_gram0_run0 0 0 5 7 (-126587037229734) true).map Grid.toRows)
private def box27762_10_gram0_right : Option (Grid 12) := box27762_10_gram0_rightRows.map Grid.ofRows
private theorem box27762_10_gram0_right_eq : splitChild? row27762Orientation.signs box27762_10_gram0_run0 0 0 5 7 (-126587037229734) true = box27762_10_gram0_right := by decide +kernel

private def box27762_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_10_gram0_left.bind (run row27762Orientation.signs 13 0xb172b162213032b5b395b1759574756476b252b797b5b2757154))).map Grid.toRows)
private def box27762_10_gram1_run0 : Option (Grid 12) := box27762_10_gram1_run0Rows.map Grid.ofRows
private theorem box27762_10_gram1_run0_eq : (box27762_10_gram0_left.bind (run row27762Orientation.signs 13 0xb172b162213032b5b395b1759574756476b252b797b5b2757154)) = box27762_10_gram1_run0 := by decide +kernel

private theorem box27762_10_gram1_run : box27762_10_gram0_left.bind (run row27762Orientation.signs 13 0xb172b162213032b5b395b1759574756476b252b797b5b2757154) = box27762_10_gram1_run0 :=
  box27762_10_gram1_run0_eq

def box27762_10_gram1 : Tree 12 := .close 13 0xb172b162213032b5b395b1759574756476b252b797b5b2757154
private theorem box27762_10_gram1_checked : box27762_10_gram1.checkToFrom row27762Orientation.signs (fun _ => false) box27762_10_gram0_left = true :=
  Tree.checkToFrom_close_eq box27762_10_gram1_run (by decide +kernel)

private def box27762_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_10_gram0_right.bind (run row27762Orientation.signs 2 0x70949754))).map Grid.toRows)
private def box27762_10_gram2_run0 : Option (Grid 12) := box27762_10_gram2_run0Rows.map Grid.ofRows
private theorem box27762_10_gram2_run0_eq : (box27762_10_gram0_right.bind (run row27762Orientation.signs 2 0x70949754)) = box27762_10_gram2_run0 := by decide +kernel

private theorem box27762_10_gram2_run : box27762_10_gram0_right.bind (run row27762Orientation.signs 2 0x70949754) = box27762_10_gram2_run0 :=
  box27762_10_gram2_run0_eq

private def box27762_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_10_gram2_run0 0 0 6 7 (94994353689935) false).map Grid.toRows)
private def box27762_10_gram2_left : Option (Grid 12) := box27762_10_gram2_leftRows.map Grid.ofRows
private theorem box27762_10_gram2_left_eq : splitChild? row27762Orientation.signs box27762_10_gram2_run0 0 0 6 7 (94994353689935) false = box27762_10_gram2_left := by decide +kernel

private def box27762_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_10_gram2_run0 0 0 6 7 (94994353689935) true).map Grid.toRows)
private def box27762_10_gram2_right : Option (Grid 12) := box27762_10_gram2_rightRows.map Grid.ofRows
private theorem box27762_10_gram2_right_eq : splitChild? row27762Orientation.signs box27762_10_gram2_run0 0 0 6 7 (94994353689935) true = box27762_10_gram2_right := by decide +kernel

private def box27762_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_10_gram2_left.bind (run row27762Orientation.signs 6 0x21303280804292b78476b276))).map Grid.toRows)
private def box27762_10_gram3_run0 : Option (Grid 12) := box27762_10_gram3_run0Rows.map Grid.ofRows
private theorem box27762_10_gram3_run0_eq : (box27762_10_gram2_left.bind (run row27762Orientation.signs 6 0x21303280804292b78476b276)) = box27762_10_gram3_run0 := by decide +kernel

private theorem box27762_10_gram3_run : box27762_10_gram2_left.bind (run row27762Orientation.signs 6 0x21303280804292b78476b276) = box27762_10_gram3_run0 :=
  box27762_10_gram3_run0_eq

private def box27762_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_10_gram3_run0 0 0 5 7 (-88989532615158) false).map Grid.toRows)
private def box27762_10_gram3_left : Option (Grid 12) := box27762_10_gram3_leftRows.map Grid.ofRows
private theorem box27762_10_gram3_left_eq : splitChild? row27762Orientation.signs box27762_10_gram3_run0 0 0 5 7 (-88989532615158) false = box27762_10_gram3_left := by decide +kernel

private def box27762_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_10_gram3_run0 0 0 5 7 (-88989532615158) true).map Grid.toRows)
private def box27762_10_gram3_right : Option (Grid 12) := box27762_10_gram3_rightRows.map Grid.ofRows
private theorem box27762_10_gram3_right_eq : splitChild? row27762Orientation.signs box27762_10_gram3_run0 0 0 5 7 (-88989532615158) true = box27762_10_gram3_right := by decide +kernel

private def box27762_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_10_gram3_left.bind (run row27762Orientation.signs 5 0xa28787a1a475b1757154))).map Grid.toRows)
private def box27762_10_gram4_run0 : Option (Grid 12) := box27762_10_gram4_run0Rows.map Grid.ofRows
private theorem box27762_10_gram4_run0_eq : (box27762_10_gram3_left.bind (run row27762Orientation.signs 5 0xa28787a1a475b1757154)) = box27762_10_gram4_run0 := by decide +kernel

private theorem box27762_10_gram4_run : box27762_10_gram3_left.bind (run row27762Orientation.signs 5 0xa28787a1a475b1757154) = box27762_10_gram4_run0 :=
  box27762_10_gram4_run0_eq

private def box27762_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_10_gram4_run0 0 0 6 7 (61886357974322) false).map Grid.toRows)
private def box27762_10_gram4_left : Option (Grid 12) := box27762_10_gram4_leftRows.map Grid.ofRows
private theorem box27762_10_gram4_left_eq : splitChild? row27762Orientation.signs box27762_10_gram4_run0 0 0 6 7 (61886357974322) false = box27762_10_gram4_left := by decide +kernel

private def box27762_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27762Orientation.signs box27762_10_gram4_run0 0 0 6 7 (61886357974322) true).map Grid.toRows)
private def box27762_10_gram4_right : Option (Grid 12) := box27762_10_gram4_rightRows.map Grid.ofRows
private theorem box27762_10_gram4_right_eq : splitChild? row27762Orientation.signs box27762_10_gram4_run0 0 0 6 7 (61886357974322) true = box27762_10_gram4_right := by decide +kernel

private def box27762_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_10_gram4_left.bind (run row27762Orientation.signs 1 0xb762))).map Grid.toRows)
private def box27762_10_gram5_run0 : Option (Grid 12) := box27762_10_gram5_run0Rows.map Grid.ofRows
private theorem box27762_10_gram5_run0_eq : (box27762_10_gram4_left.bind (run row27762Orientation.signs 1 0xb762)) = box27762_10_gram5_run0 := by decide +kernel

private theorem box27762_10_gram5_run : box27762_10_gram4_left.bind (run row27762Orientation.signs 1 0xb762) = box27762_10_gram5_run0 :=
  box27762_10_gram5_run0_eq

def box27762_10_gram5 : Tree 12 := .close 1 0xb762
private theorem box27762_10_gram5_checked : box27762_10_gram5.checkToFrom row27762Orientation.signs (fun _ => false) box27762_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box27762_10_gram5_run (by decide +kernel)

private def box27762_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_10_gram4_right.bind (run row27762Orientation.signs 26 0xa9b2a942a932a2b1ba71b271a27142519231a3212130321091b721b7a1b5b172b162a2712130321021b7b1626187b27652766175))).map Grid.toRows)
private def box27762_10_gram6_run0 : Option (Grid 12) := box27762_10_gram6_run0Rows.map Grid.ofRows
private theorem box27762_10_gram6_run0_eq : (box27762_10_gram4_right.bind (run row27762Orientation.signs 26 0xa9b2a942a932a2b1ba71b271a27142519231a3212130321091b721b7a1b5b172b162a2712130321021b7b1626187b27652766175)) = box27762_10_gram6_run0 := by decide +kernel

private theorem box27762_10_gram6_run : box27762_10_gram4_right.bind (run row27762Orientation.signs 26 0xa9b2a942a932a2b1ba71b271a27142519231a3212130321091b721b7a1b5b172b162a2712130321021b7b1626187b27652766175) = box27762_10_gram6_run0 :=
  box27762_10_gram6_run0_eq

def box27762_10_gram6 : Tree 12 := .close 26 0xa9b2a942a932a2b1ba71b271a27142519231a3212130321091b721b7a1b5b172b162a2712130321021b7b1626187b27652766175
private theorem box27762_10_gram6_checked : box27762_10_gram6.checkToFrom row27762Orientation.signs (fun _ => false) box27762_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box27762_10_gram6_run (by decide +kernel)

def box27762_10_gram4 : Tree 12 := .split 5 0xa28787a1a475b1757154 6 7 (61886357974322) box27762_10_gram5 box27762_10_gram6
private theorem box27762_10_gram4_checked : box27762_10_gram4.checkToFrom row27762Orientation.signs (fun _ => false) box27762_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box27762_10_gram4_run box27762_10_gram4_left_eq box27762_10_gram4_right_eq box27762_10_gram5_checked box27762_10_gram6_checked

private def box27762_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_10_gram3_right.bind (run row27762Orientation.signs 24 0x95325241429092402130321021b7b17571549253b16275a152a12130321021b7a175b16275a192b797b571a561759754))).map Grid.toRows)
private def box27762_10_gram7_run0 : Option (Grid 12) := box27762_10_gram7_run0Rows.map Grid.ofRows
private theorem box27762_10_gram7_run0_eq : (box27762_10_gram3_right.bind (run row27762Orientation.signs 24 0x95325241429092402130321021b7b17571549253b16275a152a12130321021b7a175b16275a192b797b571a561759754)) = box27762_10_gram7_run0 := by decide +kernel

private theorem box27762_10_gram7_run : box27762_10_gram3_right.bind (run row27762Orientation.signs 24 0x95325241429092402130321021b7b17571549253b16275a152a12130321021b7a175b16275a192b797b571a561759754) = box27762_10_gram7_run0 :=
  box27762_10_gram7_run0_eq

def box27762_10_gram7 : Tree 12 := .close 24 0x95325241429092402130321021b7b17571549253b16275a152a12130321021b7a175b16275a192b797b571a561759754
private theorem box27762_10_gram7_checked : box27762_10_gram7.checkToFrom row27762Orientation.signs (fun _ => false) box27762_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box27762_10_gram7_run (by decide +kernel)

def box27762_10_gram3 : Tree 12 := .split 6 0x21303280804292b78476b276 5 7 (-88989532615158) box27762_10_gram4 box27762_10_gram7
private theorem box27762_10_gram3_checked : box27762_10_gram3.checkToFrom row27762Orientation.signs (fun _ => false) box27762_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box27762_10_gram3_run box27762_10_gram3_left_eq box27762_10_gram3_right_eq box27762_10_gram4_checked box27762_10_gram7_checked

private def box27762_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_10_gram2_right.bind (run row27762Orientation.signs 32 0x40929042406192314290216021309120321092b797b621949764925391826072406152902160964032402130321096b792b7618797b6b276527661a57094987497649264607275a17681a67187615061406143902160964096b7618797b661a5a165709497646072a67187614061964096b7618797b684a561a5709460727681a671876196b7618797b661a5709497647681a67187619640213096b761878576a47661a5607275a17681a671876161a5a165709497644382a671328096406187847661a5a674807260727062))).map Grid.toRows)
private def box27762_10_gram8_run0 : Option (Grid 12) := box27762_10_gram8_run0Rows.map Grid.ofRows
private theorem box27762_10_gram8_run0_eq : (box27762_10_gram2_right.bind (run row27762Orientation.signs 32 0x40929042406192314290216021309120321092b797b621949764925391826072406152902160964032402130321096b792b7618797b6b276527661a57094987497649264607275a17681a67187615061406143902160964096b7618797b661a5a165709497646072a67187614061964096b7618797b684a561a5709460727681a671876196b7618797b661a5709497647681a67187619640213096b761878576a47661a5607275a17681a671876161a5a165709497644382a671328096406187847661a5a674807260727062)) = box27762_10_gram8_run0 := by decide +kernel

private def box27762_10_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_10_gram8_run0.bind (run row27762Orientation.signs 32 0x40929042406192314290216021309120321092b797b621949764925391826072406152902160964032402130321096b792b7618797b6b276527661a57094987497649264607275a17681a67187615061406143902160964096b7618797b661a5a165709497646072a67187614061964096b7618797b684a561a5709460727681a671876196b7618797b661a5))).map Grid.toRows)
private def box27762_10_gram8_run32 : Option (Grid 12) := box27762_10_gram8_run32Rows.map Grid.ofRows
private theorem box27762_10_gram8_run32_eq : (box27762_10_gram8_run0.bind (run row27762Orientation.signs 32 0x40929042406192314290216021309120321092b797b621949764925391826072406152902160964032402130321096b792b7618797b6b276527661a57094987497649264607275a17681a67187615061406143902160964096b7618797b661a5a165709497646072a67187614061964096b7618797b684a561a5709460727681a671876196b7618797b661a5)) = box27762_10_gram8_run32 := by decide +kernel

private def box27762_10_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_10_gram8_run32.bind (run row27762Orientation.signs 32 0x40929042406192314290216021309120321092b797b621949764925391826072406152902160964032402130321096b792b7618797b6b276527661a57094987497649264607275a17681a671))).map Grid.toRows)
private def box27762_10_gram8_run64 : Option (Grid 12) := box27762_10_gram8_run64Rows.map Grid.ofRows
private theorem box27762_10_gram8_run64_eq : (box27762_10_gram8_run32.bind (run row27762Orientation.signs 32 0x40929042406192314290216021309120321092b797b621949764925391826072406152902160964032402130321096b792b7618797b6b276527661a57094987497649264607275a17681a671)) = box27762_10_gram8_run64 := by decide +kernel

private def box27762_10_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27762_10_gram8_run64.bind (run row27762Orientation.signs 6 0x409290424061923142902160))).map Grid.toRows)
private def box27762_10_gram8_run96 : Option (Grid 12) := box27762_10_gram8_run96Rows.map Grid.ofRows
private theorem box27762_10_gram8_run96_eq : (box27762_10_gram8_run64.bind (run row27762Orientation.signs 6 0x409290424061923142902160)) = box27762_10_gram8_run96 := by decide +kernel

private theorem box27762_10_gram8_run : box27762_10_gram2_right.bind (run row27762Orientation.signs 102 0x40929042406192314290216021309120321092b797b621949764925391826072406152902160964032402130321096b792b7618797b6b276527661a57094987497649264607275a17681a67187615061406143902160964096b7618797b661a5a165709497646072a67187614061964096b7618797b684a561a5709460727681a671876196b7618797b661a5709497647681a67187619640213096b761878576a47661a5607275a17681a671876161a5a165709497644382a671328096406187847661a5a674807260727062) = box27762_10_gram8_run96 :=
  run_from_eq row27762Orientation.signs 32 70 0x40929042406192314290216021309120321092b797b621949764925391826072406152902160964032402130321096b792b7618797b6b276527661a57094987497649264607275a17681a67187615061406143902160964096b7618797b661a5a165709497646072a67187614061964096b7618797b684a561a5709460727681a671876196b7618797b661a5709497647681a67187619640213096b761878576a47661a5607275a17681a671876161a5a165709497644382a671328096406187847661a5a674807260727062 box27762_10_gram8_run0_eq (run_from_eq row27762Orientation.signs 32 38 0x40929042406192314290216021309120321092b797b621949764925391826072406152902160964032402130321096b792b7618797b6b276527661a57094987497649264607275a17681a67187615061406143902160964096b7618797b661a5a165709497646072a67187614061964096b7618797b684a561a5709460727681a671876196b7618797b661a5 box27762_10_gram8_run32_eq (run_from_eq row27762Orientation.signs 32 6 0x40929042406192314290216021309120321092b797b621949764925391826072406152902160964032402130321096b792b7618797b6b276527661a57094987497649264607275a17681a671 box27762_10_gram8_run64_eq (box27762_10_gram8_run96_eq)))

def box27762_10_gram8 : Tree 12 := .close 102 0x40929042406192314290216021309120321092b797b621949764925391826072406152902160964032402130321096b792b7618797b6b276527661a57094987497649264607275a17681a67187615061406143902160964096b7618797b661a5a165709497646072a67187614061964096b7618797b684a561a5709460727681a671876196b7618797b661a5709497647681a67187619640213096b761878576a47661a5607275a17681a671876161a5a165709497644382a671328096406187847661a5a674807260727062
private theorem box27762_10_gram8_checked : box27762_10_gram8.checkToFrom row27762Orientation.signs (fun _ => false) box27762_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box27762_10_gram8_run (by decide +kernel)

def box27762_10_gram2 : Tree 12 := .split 2 0x70949754 6 7 (94994353689935) box27762_10_gram3 box27762_10_gram8
private theorem box27762_10_gram2_checked : box27762_10_gram2.checkToFrom row27762Orientation.signs (fun _ => false) box27762_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27762_10_gram2_run box27762_10_gram2_left_eq box27762_10_gram2_right_eq box27762_10_gram3_checked box27762_10_gram8_checked

def box27762_10_gram0 : Tree 12 := .split 9 0x618787a1328087baa9b5b1a5756452636042 5 7 (-126587037229734) box27762_10_gram1 box27762_10_gram2
private theorem box27762_10_gram0_checked : box27762_10_gram0.checkToFrom row27762Orientation.signs (fun _ => false) box27762_10_start = true :=
  Tree.checkToFrom_split_eq box27762_10_gram0_run box27762_10_gram0_left_eq box27762_10_gram0_right_eq box27762_10_gram1_checked box27762_10_gram2_checked

def box27762_10 : CoherenceTree 12 := .box box27762_10_gram0

theorem box27762_10_checked : box27762_10.withAngles row27762Pattern row27762Orientation.signs row27762Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27762Pattern) (s := row27762Orientation.signs) (cuts := row27762Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27762_10_gram0)
    box27762_10_start_eq box27762_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
