module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram1567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1543_right.bind (run row27686Orientation.signs 10 0xa27332a0a03182a7a27387a175a154a1a471a371))).map Grid.toRows)
private def box27686_19_gram1567_run0 : Option (Grid 12) := box27686_19_gram1567_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1567_run0_eq : (box27686_19_gram1543_right.bind (run row27686Orientation.signs 10 0xa27332a0a03182a7a27387a175a154a1a471a371)) = box27686_19_gram1567_run0 := by decide +kernel

private theorem box27686_19_gram1567_run : box27686_19_gram1543_right.bind (run row27686Orientation.signs 10 0xa27332a0a03182a7a27387a175a154a1a471a371) = box27686_19_gram1567_run0 :=
  box27686_19_gram1567_run0_eq

private def box27686_19_gram1567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1567_run0 0 0 3 7 (76643224788993) false).map Grid.toRows)
private def box27686_19_gram1567_left : Option (Grid 12) := box27686_19_gram1567_leftRows.map Grid.ofRows
private theorem box27686_19_gram1567_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1567_run0 0 0 3 7 (76643224788993) false = box27686_19_gram1567_left := by decide +kernel

private def box27686_19_gram1567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1567_run0 0 0 3 7 (76643224788993) true).map Grid.toRows)
private def box27686_19_gram1567_right : Option (Grid 12) := box27686_19_gram1567_rightRows.map Grid.ofRows
private theorem box27686_19_gram1567_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1567_run0 0 0 3 7 (76643224788993) true = box27686_19_gram1567_right := by decide +kernel

private def box27686_19_gram1568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1567_left.bind (run row27686Orientation.signs 10 0x32a0a27332a0a27332a043a7a073a072a3717031))).map Grid.toRows)
private def box27686_19_gram1568_run0 : Option (Grid 12) := box27686_19_gram1568_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1568_run0_eq : (box27686_19_gram1567_left.bind (run row27686Orientation.signs 10 0x32a0a27332a0a27332a043a7a073a072a3717031)) = box27686_19_gram1568_run0 := by decide +kernel

private theorem box27686_19_gram1568_run : box27686_19_gram1567_left.bind (run row27686Orientation.signs 10 0x32a0a27332a0a27332a043a7a073a072a3717031) = box27686_19_gram1568_run0 :=
  box27686_19_gram1568_run0_eq

private def box27686_19_gram1568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1568_run0 0 0 1 7 (-35337628032461) false).map Grid.toRows)
private def box27686_19_gram1568_left : Option (Grid 12) := box27686_19_gram1568_leftRows.map Grid.ofRows
private theorem box27686_19_gram1568_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1568_run0 0 0 1 7 (-35337628032461) false = box27686_19_gram1568_left := by decide +kernel

private def box27686_19_gram1568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1568_run0 0 0 1 7 (-35337628032461) true).map Grid.toRows)
private def box27686_19_gram1568_right : Option (Grid 12) := box27686_19_gram1568_rightRows.map Grid.ofRows
private theorem box27686_19_gram1568_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1568_run0 0 0 1 7 (-35337628032461) true = box27686_19_gram1568_right := by decide +kernel

private def box27686_19_gram1569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1568_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671862176216321984086b996b884a798b6617587a382a3817321738073a37296718621762132a0984084a721a7617587a382a380a3a273827381732173a073a372762132a021a761a587a3a2732173a0739753a6537653a372635280a15371954153419731403132a0632032a7a2735273a0739143a072607275a15471a371537143717031))).map Grid.toRows)
private def box27686_19_gram1569_run0 : Option (Grid 12) := box27686_19_gram1569_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1569_run0_eq : (box27686_19_gram1568_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671862176216321984086b996b884a798b6617587a382a3817321738073a37296718621762132a0984084a721a7617587a382a380a3a273827381732173a073a372762132a021a761a587a3a2732173a0739753a6537653a372635280a15371954153419731403132a0632032a7a2735273a0739143a072607275a15471a371537143717031)) = box27686_19_gram1569_run0 := by decide +kernel

private def box27686_19_gram1569_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1569_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671862176216321984086b996b884a798b6617587a382a3817321738073a37296718621762132a0984084a721a7617587a382a380a3a273827381732173a073a372762132a0))).map Grid.toRows)
private def box27686_19_gram1569_run32 : Option (Grid 12) := box27686_19_gram1569_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1569_run32_eq : (box27686_19_gram1569_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671862176216321984086b996b884a798b6617587a382a3817321738073a37296718621762132a0984084a721a7617587a382a380a3a273827381732173a073a372762132a0)) = box27686_19_gram1569_run32 := by decide +kernel

private def box27686_19_gram1569_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1569_run32.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967186217621))).map Grid.toRows)
private def box27686_19_gram1569_run64 : Option (Grid 12) := box27686_19_gram1569_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1569_run64_eq : (box27686_19_gram1569_run32.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967186217621)) = box27686_19_gram1569_run64 := by decide +kernel

private theorem box27686_19_gram1569_run : box27686_19_gram1568_left.bind (run row27686Orientation.signs 71 0x63b996b8b39898b69671862176216321984086b996b884a798b6617587a382a3817321738073a37296718621762132a0984084a721a7617587a382a380a3a273827381732173a073a372762132a021a761a587a3a2732173a0739753a6537653a372635280a15371954153419731403132a0632032a7a2735273a0739143a072607275a15471a371537143717031) = box27686_19_gram1569_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x63b996b8b39898b69671862176216321984086b996b884a798b6617587a382a3817321738073a37296718621762132a0984084a721a7617587a382a380a3a273827381732173a073a372762132a021a761a587a3a2732173a0739753a6537653a372635280a15371954153419731403132a0632032a7a2735273a0739143a072607275a15471a371537143717031 box27686_19_gram1569_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x63b996b8b39898b69671862176216321984086b996b884a798b6617587a382a3817321738073a37296718621762132a0984084a721a7617587a382a380a3a273827381732173a073a372762132a0 box27686_19_gram1569_run32_eq (box27686_19_gram1569_run64_eq))

def box27686_19_gram1569 : Tree 12 := .close 71 0x63b996b8b39898b69671862176216321984086b996b884a798b6617587a382a3817321738073a37296718621762132a0984084a721a7617587a382a380a3a273827381732173a073a372762132a021a761a587a3a2732173a0739753a6537653a372635280a15371954153419731403132a0632032a7a2735273a0739143a072607275a15471a371537143717031
private theorem box27686_19_gram1569_checked : box27686_19_gram1569.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1568_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1569_run (by decide +kernel)

private def box27686_19_gram1570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1568_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371))).map Grid.toRows)
private def box27686_19_gram1570_run0 : Option (Grid 12) := box27686_19_gram1570_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1570_run0_eq : (box27686_19_gram1568_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371)) = box27686_19_gram1570_run0 := by decide +kernel

private theorem box27686_19_gram1570_run : box27686_19_gram1568_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371) = box27686_19_gram1570_run0 :=
  box27686_19_gram1570_run0_eq

def box27686_19_gram1570 : Tree 12 := .close 5 0x312032a721a7a273a371
private theorem box27686_19_gram1570_checked : box27686_19_gram1570.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1568_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1570_run (by decide +kernel)

def box27686_19_gram1568 : Tree 12 := .split 10 0x32a0a27332a0a27332a043a7a073a072a3717031 1 7 (-35337628032461) box27686_19_gram1569 box27686_19_gram1570
private theorem box27686_19_gram1568_checked : box27686_19_gram1568.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1567_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1568_run box27686_19_gram1568_left_eq box27686_19_gram1568_right_eq box27686_19_gram1569_checked box27686_19_gram1570_checked

private def box27686_19_gram1571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1567_right.bind (run row27686Orientation.signs 24 0x312032a721a7a273a372a3212130321021a7a273a3722130321021a7a27332a0213032a7a273a073a072a371703132a0))).map Grid.toRows)
private def box27686_19_gram1571_run0 : Option (Grid 12) := box27686_19_gram1571_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1571_run0_eq : (box27686_19_gram1567_right.bind (run row27686Orientation.signs 24 0x312032a721a7a273a372a3212130321021a7a273a3722130321021a7a27332a0213032a7a273a073a072a371703132a0)) = box27686_19_gram1571_run0 := by decide +kernel

private theorem box27686_19_gram1571_run : box27686_19_gram1567_right.bind (run row27686Orientation.signs 24 0x312032a721a7a273a372a3212130321021a7a273a3722130321021a7a27332a0213032a7a273a073a072a371703132a0) = box27686_19_gram1571_run0 :=
  box27686_19_gram1571_run0_eq

def box27686_19_gram1571 : Tree 12 := .close 24 0x312032a721a7a273a372a3212130321021a7a273a3722130321021a7a27332a0213032a7a273a073a072a371703132a0
private theorem box27686_19_gram1571_checked : box27686_19_gram1571.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1567_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1571_run (by decide +kernel)

def box27686_19_gram1567 : Tree 12 := .split 10 0xa27332a0a03182a7a27387a175a154a1a471a371 3 7 (76643224788993) box27686_19_gram1568 box27686_19_gram1571
theorem box27686_19_gram1567_checked : box27686_19_gram1567.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1543_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1567_run box27686_19_gram1567_left_eq box27686_19_gram1567_right_eq box27686_19_gram1568_checked box27686_19_gram1571_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
