module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box10.Bounds

/-! # Gram checks for row 27688 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27688_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram17_right.bind (run row27688Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27688_10_gram57_run0 : Option (Grid 12) := box27688_10_gram57_run0Rows.map Grid.ofRows
private theorem box27688_10_gram57_run0_eq : (box27688_10_gram17_right.bind (run row27688Orientation.signs 1 0x7541)) = box27688_10_gram57_run0 := by decide +kernel

private theorem box27688_10_gram57_run : box27688_10_gram17_right.bind (run row27688Orientation.signs 1 0x7541) = box27688_10_gram57_run0 :=
  box27688_10_gram57_run0_eq

private def box27688_10_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram57_run0 0 0 3 7 (62565308884137) false).map Grid.toRows)
private def box27688_10_gram57_left : Option (Grid 12) := box27688_10_gram57_leftRows.map Grid.ofRows
private theorem box27688_10_gram57_left_eq : splitChild? row27688Orientation.signs box27688_10_gram57_run0 0 0 3 7 (62565308884137) false = box27688_10_gram57_left := by decide +kernel

private def box27688_10_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram57_run0 0 0 3 7 (62565308884137) true).map Grid.toRows)
private def box27688_10_gram57_right : Option (Grid 12) := box27688_10_gram57_rightRows.map Grid.ofRows
private theorem box27688_10_gram57_right_eq : splitChild? row27688Orientation.signs box27688_10_gram57_run0 0 0 3 7 (62565308884137) true = box27688_10_gram57_right := by decide +kernel

private theorem box27688_10_gram58_run : box27688_10_gram57_left.bind (run row27688Orientation.signs 0 0x0) = box27688_10_gram57_left :=
  run_from_zero row27688Orientation.signs 0 box27688_10_gram57_left

private def box27688_10_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram57_left 0 0 1 7 (-47045584883691) false).map Grid.toRows)
private def box27688_10_gram58_left : Option (Grid 12) := box27688_10_gram58_leftRows.map Grid.ofRows
private theorem box27688_10_gram58_left_eq : splitChild? row27688Orientation.signs box27688_10_gram57_left 0 0 1 7 (-47045584883691) false = box27688_10_gram58_left := by decide +kernel

private def box27688_10_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram57_left 0 0 1 7 (-47045584883691) true).map Grid.toRows)
private def box27688_10_gram58_right : Option (Grid 12) := box27688_10_gram58_rightRows.map Grid.ofRows
private theorem box27688_10_gram58_right_eq : splitChild? row27688Orientation.signs box27688_10_gram57_left 0 0 1 7 (-47045584883691) true = box27688_10_gram58_right := by decide +kernel

private def box27688_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram58_left.bind (run row27688Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27688_10_gram59_run0 : Option (Grid 12) := box27688_10_gram59_run0Rows.map Grid.ofRows
private theorem box27688_10_gram59_run0_eq : (box27688_10_gram58_left.bind (run row27688Orientation.signs 1 0x5471)) = box27688_10_gram59_run0 := by decide +kernel

private theorem box27688_10_gram59_run : box27688_10_gram58_left.bind (run row27688Orientation.signs 1 0x5471) = box27688_10_gram59_run0 :=
  box27688_10_gram59_run0_eq

private def box27688_10_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram59_run0 0 0 3 7 (43485513874193) false).map Grid.toRows)
private def box27688_10_gram59_left : Option (Grid 12) := box27688_10_gram59_leftRows.map Grid.ofRows
private theorem box27688_10_gram59_left_eq : splitChild? row27688Orientation.signs box27688_10_gram59_run0 0 0 3 7 (43485513874193) false = box27688_10_gram59_left := by decide +kernel

private def box27688_10_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram59_run0 0 0 3 7 (43485513874193) true).map Grid.toRows)
private def box27688_10_gram59_right : Option (Grid 12) := box27688_10_gram59_rightRows.map Grid.ofRows
private theorem box27688_10_gram59_right_eq : splitChild? row27688Orientation.signs box27688_10_gram59_run0 0 0 3 7 (43485513874193) true = box27688_10_gram59_right := by decide +kernel

private def box27688_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram59_left.bind (run row27688Orientation.signs 23 0x21732130321021732130321021732130321021303210217332104375217353712130b37575813270a38781737031))).map Grid.toRows)
private def box27688_10_gram60_run0 : Option (Grid 12) := box27688_10_gram60_run0Rows.map Grid.ofRows
private theorem box27688_10_gram60_run0_eq : (box27688_10_gram59_left.bind (run row27688Orientation.signs 23 0x21732130321021732130321021732130321021303210217332104375217353712130b37575813270a38781737031)) = box27688_10_gram60_run0 := by decide +kernel

private theorem box27688_10_gram60_run : box27688_10_gram59_left.bind (run row27688Orientation.signs 23 0x21732130321021732130321021732130321021303210217332104375217353712130b37575813270a38781737031) = box27688_10_gram60_run0 :=
  box27688_10_gram60_run0_eq

private def box27688_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram60_run0 0 0 1 7 (-58365517893412) false).map Grid.toRows)
private def box27688_10_gram60_left : Option (Grid 12) := box27688_10_gram60_leftRows.map Grid.ofRows
private theorem box27688_10_gram60_left_eq : splitChild? row27688Orientation.signs box27688_10_gram60_run0 0 0 1 7 (-58365517893412) false = box27688_10_gram60_left := by decide +kernel

private def box27688_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram60_run0 0 0 1 7 (-58365517893412) true).map Grid.toRows)
private def box27688_10_gram60_right : Option (Grid 12) := box27688_10_gram60_rightRows.map Grid.ofRows
private theorem box27688_10_gram60_right_eq : splitChild? row27688Orientation.signs box27688_10_gram60_run0 0 0 1 7 (-58365517893412) true = box27688_10_gram60_right := by decide +kernel

private def box27688_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram60_left.bind (run row27688Orientation.signs 14 0xa940b175b571a4714031b1a7b0a7a187a087b1738073537143717031))).map Grid.toRows)
private def box27688_10_gram61_run0 : Option (Grid 12) := box27688_10_gram61_run0Rows.map Grid.ofRows
private theorem box27688_10_gram61_run0_eq : (box27688_10_gram60_left.bind (run row27688Orientation.signs 14 0xa940b175b571a4714031b1a7b0a7a187a087b1738073537143717031)) = box27688_10_gram61_run0 := by decide +kernel

private theorem box27688_10_gram61_run : box27688_10_gram60_left.bind (run row27688Orientation.signs 14 0xa940b175b571a4714031b1a7b0a7a187a087b1738073537143717031) = box27688_10_gram61_run0 :=
  box27688_10_gram61_run0_eq

private def box27688_10_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram61_run0 0 0 3 7 (33945616369221) false).map Grid.toRows)
private def box27688_10_gram61_left : Option (Grid 12) := box27688_10_gram61_leftRows.map Grid.ofRows
private theorem box27688_10_gram61_left_eq : splitChild? row27688Orientation.signs box27688_10_gram61_run0 0 0 3 7 (33945616369221) false = box27688_10_gram61_left := by decide +kernel

private def box27688_10_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram61_run0 0 0 3 7 (33945616369221) true).map Grid.toRows)
private def box27688_10_gram61_right : Option (Grid 12) := box27688_10_gram61_rightRows.map Grid.ofRows
private theorem box27688_10_gram61_right_eq : splitChild? row27688Orientation.signs box27688_10_gram61_run0 0 0 3 7 (33945616369221) true = box27688_10_gram61_right := by decide +kernel

private def box27688_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram61_left.bind (run row27688Orientation.signs 32 0x7152753275a1321052b621a5a175b573b2737532b37152b6b394b573b2735273b1735371b4903210a287b39475a390a32173b073b3715371b490a9403210b1a575a390a3a1732173b073a073a471b371403182703270a940a387a187a087b1a5b5738273b173a17381738073b371a3715371437170313270))).map Grid.toRows)
private def box27688_10_gram62_run0 : Option (Grid 12) := box27688_10_gram62_run0Rows.map Grid.ofRows
private theorem box27688_10_gram62_run0_eq : (box27688_10_gram61_left.bind (run row27688Orientation.signs 32 0x7152753275a1321052b621a5a175b573b2737532b37152b6b394b573b2735273b1735371b4903210a287b39475a390a32173b073b3715371b490a9403210b1a575a390a3a1732173b073a073a471b371403182703270a940a387a187a087b1a5b5738273b173a17381738073b371a3715371437170313270)) = box27688_10_gram62_run0 := by decide +kernel

private def box27688_10_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram62_run0.bind (run row27688Orientation.signs 28 0x7152753275a1321052b621a5a175b573b2737532b37152b6b394b573b2735273b1735371b4903210a287b39475a390a32173b073b3715371))).map Grid.toRows)
private def box27688_10_gram62_run32 : Option (Grid 12) := box27688_10_gram62_run32Rows.map Grid.ofRows
private theorem box27688_10_gram62_run32_eq : (box27688_10_gram62_run0.bind (run row27688Orientation.signs 28 0x7152753275a1321052b621a5a175b573b2737532b37152b6b394b573b2735273b1735371b4903210a287b39475a390a32173b073b3715371)) = box27688_10_gram62_run32 := by decide +kernel

private theorem box27688_10_gram62_run : box27688_10_gram61_left.bind (run row27688Orientation.signs 60 0x7152753275a1321052b621a5a175b573b2737532b37152b6b394b573b2735273b1735371b4903210a287b39475a390a32173b073b3715371b490a9403210b1a575a390a3a1732173b073a073a471b371403182703270a940a387a187a087b1a5b5738273b173a17381738073b371a3715371437170313270) = box27688_10_gram62_run32 :=
  run_from_eq row27688Orientation.signs 32 28 0x7152753275a1321052b621a5a175b573b2737532b37152b6b394b573b2735273b1735371b4903210a287b39475a390a32173b073b3715371b490a9403210b1a575a390a3a1732173b073a073a471b371403182703270a940a387a187a087b1a5b5738273b173a17381738073b371a3715371437170313270 box27688_10_gram62_run0_eq (box27688_10_gram62_run32_eq)

def box27688_10_gram62 : Tree 12 := .close 60 0x7152753275a1321052b621a5a175b573b2737532b37152b6b394b573b2735273b1735371b4903210a287b39475a390a32173b073b3715371b490a9403210b1a575a390a3a1732173b073a073a471b371403182703270a940a387a187a087b1a5b5738273b173a17381738073b371a3715371437170313270
private theorem box27688_10_gram62_checked : box27688_10_gram62.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram61_left = true :=
  Tree.checkToFrom_close_eq box27688_10_gram62_run (by decide +kernel)

private def box27688_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram61_right.bind (run row27688Orientation.signs 11 0x735252b675a352a3b573b273b3713270b3a9a3877031))).map Grid.toRows)
private def box27688_10_gram63_run0 : Option (Grid 12) := box27688_10_gram63_run0Rows.map Grid.ofRows
private theorem box27688_10_gram63_run0_eq : (box27688_10_gram61_right.bind (run row27688Orientation.signs 11 0x735252b675a352a3b573b273b3713270b3a9a3877031)) = box27688_10_gram63_run0 := by decide +kernel

private theorem box27688_10_gram63_run : box27688_10_gram61_right.bind (run row27688Orientation.signs 11 0x735252b675a352a3b573b273b3713270b3a9a3877031) = box27688_10_gram63_run0 :=
  box27688_10_gram63_run0_eq

def box27688_10_gram63 : Tree 12 := .close 11 0x735252b675a352a3b573b273b3713270b3a9a3877031
private theorem box27688_10_gram63_checked : box27688_10_gram63.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram61_right = true :=
  Tree.checkToFrom_close_eq box27688_10_gram63_run (by decide +kernel)

def box27688_10_gram61 : Tree 12 := .split 14 0xa940b175b571a4714031b1a7b0a7a187a087b1738073537143717031 3 7 (33945616369221) box27688_10_gram62 box27688_10_gram63
private theorem box27688_10_gram61_checked : box27688_10_gram61.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram60_left = true :=
  Tree.checkToFrom_split_eq box27688_10_gram61_run box27688_10_gram61_left_eq box27688_10_gram61_right_eq box27688_10_gram62_checked box27688_10_gram63_checked

private def box27688_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram60_right.bind (run row27688Orientation.signs 32 0xa75175a871a885a781a7a18771a5a175753275a185715371321052b6a175b273527321737532b571b37153712130321052b6b1a5a175b2732173753221303210b3a952b6b27352732173a94021303210b3a990a32173b371a94021303210b1752173b571a471a3715371403121303210b1a7a187a087b175b573b17381732173807375814371703121303210))).map Grid.toRows)
private def box27688_10_gram64_run0 : Option (Grid 12) := box27688_10_gram64_run0Rows.map Grid.ofRows
private theorem box27688_10_gram64_run0_eq : (box27688_10_gram60_right.bind (run row27688Orientation.signs 32 0xa75175a871a885a781a7a18771a5a175753275a185715371321052b6a175b273527321737532b571b37153712130321052b6b1a5a175b2732173753221303210b3a952b6b27352732173a94021303210b3a990a32173b371a94021303210b1752173b571a471a3715371403121303210b1a7a187a087b175b573b17381732173807375814371703121303210)) = box27688_10_gram64_run0 := by decide +kernel

private def box27688_10_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram64_run0.bind (run row27688Orientation.signs 32 0xa75175a871a885a781a7a18771a5a175753275a185715371321052b6a175b273527321737532b571b37153712130321052b6b1a5a175b2732173753221303210b3a952b6b27352732173a940))).map Grid.toRows)
private def box27688_10_gram64_run32 : Option (Grid 12) := box27688_10_gram64_run32Rows.map Grid.ofRows
private theorem box27688_10_gram64_run32_eq : (box27688_10_gram64_run0.bind (run row27688Orientation.signs 32 0xa75175a871a885a781a7a18771a5a175753275a185715371321052b6a175b273527321737532b571b37153712130321052b6b1a5a175b2732173753221303210b3a952b6b27352732173a940)) = box27688_10_gram64_run32 := by decide +kernel

private def box27688_10_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram64_run32.bind (run row27688Orientation.signs 6 0xa75175a871a885a781a7a187))).map Grid.toRows)
private def box27688_10_gram64_run64 : Option (Grid 12) := box27688_10_gram64_run64Rows.map Grid.ofRows
private theorem box27688_10_gram64_run64_eq : (box27688_10_gram64_run32.bind (run row27688Orientation.signs 6 0xa75175a871a885a781a7a187)) = box27688_10_gram64_run64 := by decide +kernel

private theorem box27688_10_gram64_run : box27688_10_gram60_right.bind (run row27688Orientation.signs 70 0xa75175a871a885a781a7a18771a5a175753275a185715371321052b6a175b273527321737532b571b37153712130321052b6b1a5a175b2732173753221303210b3a952b6b27352732173a94021303210b3a990a32173b371a94021303210b1752173b571a471a3715371403121303210b1a7a187a087b175b573b17381732173807375814371703121303210) = box27688_10_gram64_run64 :=
  run_from_eq row27688Orientation.signs 32 38 0xa75175a871a885a781a7a18771a5a175753275a185715371321052b6a175b273527321737532b571b37153712130321052b6b1a5a175b2732173753221303210b3a952b6b27352732173a94021303210b3a990a32173b371a94021303210b1752173b571a471a3715371403121303210b1a7a187a087b175b573b17381732173807375814371703121303210 box27688_10_gram64_run0_eq (run_from_eq row27688Orientation.signs 32 6 0xa75175a871a885a781a7a18771a5a175753275a185715371321052b6a175b273527321737532b571b37153712130321052b6b1a5a175b2732173753221303210b3a952b6b27352732173a940 box27688_10_gram64_run32_eq (box27688_10_gram64_run64_eq))

def box27688_10_gram64 : Tree 12 := .close 70 0xa75175a871a885a781a7a18771a5a175753275a185715371321052b6a175b273527321737532b571b37153712130321052b6b1a5a175b2732173753221303210b3a952b6b27352732173a94021303210b3a990a32173b371a94021303210b1752173b571a471a3715371403121303210b1a7a187a087b175b573b17381732173807375814371703121303210
private theorem box27688_10_gram64_checked : box27688_10_gram64.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram60_right = true :=
  Tree.checkToFrom_close_eq box27688_10_gram64_run (by decide +kernel)

def box27688_10_gram60 : Tree 12 := .split 23 0x21732130321021732130321021732130321021303210217332104375217353712130b37575813270a38781737031 1 7 (-58365517893412) box27688_10_gram61 box27688_10_gram64
private theorem box27688_10_gram60_checked : box27688_10_gram60.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram59_left = true :=
  Tree.checkToFrom_split_eq box27688_10_gram60_run box27688_10_gram60_left_eq box27688_10_gram60_right_eq box27688_10_gram61_checked box27688_10_gram64_checked

private def box27688_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram59_right.bind (run row27688Orientation.signs 11 0x403143a7a471b3a9b5a775a3a973a173a387a0877031))).map Grid.toRows)
private def box27688_10_gram65_run0 : Option (Grid 12) := box27688_10_gram65_run0Rows.map Grid.ofRows
private theorem box27688_10_gram65_run0_eq : (box27688_10_gram59_right.bind (run row27688Orientation.signs 11 0x403143a7a471b3a9b5a775a3a973a173a387a0877031)) = box27688_10_gram65_run0 := by decide +kernel

private theorem box27688_10_gram65_run : box27688_10_gram59_right.bind (run row27688Orientation.signs 11 0x403143a7a471b3a9b5a775a3a973a173a387a0877031) = box27688_10_gram65_run0 :=
  box27688_10_gram65_run0_eq

private def box27688_10_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram65_run0 0 0 1 7 (-58365517893412) false).map Grid.toRows)
private def box27688_10_gram65_left : Option (Grid 12) := box27688_10_gram65_leftRows.map Grid.ofRows
private theorem box27688_10_gram65_left_eq : splitChild? row27688Orientation.signs box27688_10_gram65_run0 0 0 1 7 (-58365517893412) false = box27688_10_gram65_left := by decide +kernel

private def box27688_10_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram65_run0 0 0 1 7 (-58365517893412) true).map Grid.toRows)
private def box27688_10_gram65_right : Option (Grid 12) := box27688_10_gram65_rightRows.map Grid.ofRows
private theorem box27688_10_gram65_right_eq : splitChild? row27688Orientation.signs box27688_10_gram65_run0 0 0 1 7 (-58365517893412) true = box27688_10_gram65_right := by decide +kernel

private def box27688_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram65_left.bind (run row27688Orientation.signs 32 0xb3a952b6b375b26575a3b2735273b5627532b571537170515031a9b03270b3a952b6b375b26575a390a3b2735273b173b073a073b072b5627532b57153717051a9b0b3a952b6b375b26590a3b273b173b073b0727532b571a9b0b3a952b6b26590a3b273b173b073b072a9b0b3a952b6b26590a35273b5715031a9b0b073a073b07252b6b265b27352b6b37575a3b2735273b173b57153713270b375b17575a3b573b173b3a970515031a940a073a4715371705150314031a187b375b17575a381735073537143717031))).map Grid.toRows)
private def box27688_10_gram66_run0 : Option (Grid 12) := box27688_10_gram66_run0Rows.map Grid.ofRows
private theorem box27688_10_gram66_run0_eq : (box27688_10_gram65_left.bind (run row27688Orientation.signs 32 0xb3a952b6b375b26575a3b2735273b5627532b571537170515031a9b03270b3a952b6b375b26575a390a3b2735273b173b073a073b072b5627532b57153717051a9b0b3a952b6b375b26590a3b273b173b073b0727532b571a9b0b3a952b6b26590a3b273b173b073b072a9b0b3a952b6b26590a35273b5715031a9b0b073a073b07252b6b265b27352b6b37575a3b2735273b173b57153713270b375b17575a3b573b173b3a970515031a940a073a4715371705150314031a187b375b17575a381735073537143717031)) = box27688_10_gram66_run0 := by decide +kernel

private def box27688_10_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram66_run0.bind (run row27688Orientation.signs 32 0xb3a952b6b375b26575a3b2735273b5627532b571537170515031a9b03270b3a952b6b375b26575a390a3b2735273b173b073a073b072b5627532b57153717051a9b0b3a952b6b375b26590a3b273b173b073b0727532b571a9b0b3a952b6b26590a3b273b173b073b072a9b0b3a952b6b26590a35273b5715031a9b0b073a073b07252b6b265b27352b6))).map Grid.toRows)
private def box27688_10_gram66_run32 : Option (Grid 12) := box27688_10_gram66_run32Rows.map Grid.ofRows
private theorem box27688_10_gram66_run32_eq : (box27688_10_gram66_run0.bind (run row27688Orientation.signs 32 0xb3a952b6b375b26575a3b2735273b5627532b571537170515031a9b03270b3a952b6b375b26575a390a3b2735273b173b073a073b072b5627532b57153717051a9b0b3a952b6b375b26590a3b273b173b073b0727532b571a9b0b3a952b6b26590a3b273b173b073b072a9b0b3a952b6b26590a35273b5715031a9b0b073a073b07252b6b265b27352b6)) = box27688_10_gram66_run32 := by decide +kernel

private def box27688_10_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram66_run32.bind (run row27688Orientation.signs 32 0xb3a952b6b375b26575a3b2735273b5627532b571537170515031a9b03270b3a952b6b375b26575a390a3b2735273b173b073a073b072b5627532b57153717051a9b0b3a952b6b375b265))).map Grid.toRows)
private def box27688_10_gram66_run64 : Option (Grid 12) := box27688_10_gram66_run64Rows.map Grid.ofRows
private theorem box27688_10_gram66_run64_eq : (box27688_10_gram66_run32.bind (run row27688Orientation.signs 32 0xb3a952b6b375b26575a3b2735273b5627532b571537170515031a9b03270b3a952b6b375b26575a390a3b2735273b173b073a073b072b5627532b57153717051a9b0b3a952b6b375b265)) = box27688_10_gram66_run64 := by decide +kernel

private def box27688_10_gram66_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram66_run64.bind (run row27688Orientation.signs 5 0xb3a952b6b375b26575a3))).map Grid.toRows)
private def box27688_10_gram66_run96 : Option (Grid 12) := box27688_10_gram66_run96Rows.map Grid.ofRows
private theorem box27688_10_gram66_run96_eq : (box27688_10_gram66_run64.bind (run row27688Orientation.signs 5 0xb3a952b6b375b26575a3)) = box27688_10_gram66_run96 := by decide +kernel

private theorem box27688_10_gram66_run : box27688_10_gram65_left.bind (run row27688Orientation.signs 101 0xb3a952b6b375b26575a3b2735273b5627532b571537170515031a9b03270b3a952b6b375b26575a390a3b2735273b173b073a073b072b5627532b57153717051a9b0b3a952b6b375b26590a3b273b173b073b0727532b571a9b0b3a952b6b26590a3b273b173b073b072a9b0b3a952b6b26590a35273b5715031a9b0b073a073b07252b6b265b27352b6b37575a3b2735273b173b57153713270b375b17575a3b573b173b3a970515031a940a073a4715371705150314031a187b375b17575a381735073537143717031) = box27688_10_gram66_run96 :=
  run_from_eq row27688Orientation.signs 32 69 0xb3a952b6b375b26575a3b2735273b5627532b571537170515031a9b03270b3a952b6b375b26575a390a3b2735273b173b073a073b072b5627532b57153717051a9b0b3a952b6b375b26590a3b273b173b073b0727532b571a9b0b3a952b6b26590a3b273b173b073b072a9b0b3a952b6b26590a35273b5715031a9b0b073a073b07252b6b265b27352b6b37575a3b2735273b173b57153713270b375b17575a3b573b173b3a970515031a940a073a4715371705150314031a187b375b17575a381735073537143717031 box27688_10_gram66_run0_eq (run_from_eq row27688Orientation.signs 32 37 0xb3a952b6b375b26575a3b2735273b5627532b571537170515031a9b03270b3a952b6b375b26575a390a3b2735273b173b073a073b072b5627532b57153717051a9b0b3a952b6b375b26590a3b273b173b073b0727532b571a9b0b3a952b6b26590a3b273b173b073b072a9b0b3a952b6b26590a35273b5715031a9b0b073a073b07252b6b265b27352b6 box27688_10_gram66_run32_eq (run_from_eq row27688Orientation.signs 32 5 0xb3a952b6b375b26575a3b2735273b5627532b571537170515031a9b03270b3a952b6b375b26575a390a3b2735273b173b073a073b072b5627532b57153717051a9b0b3a952b6b375b265 box27688_10_gram66_run64_eq (box27688_10_gram66_run96_eq)))

private def box27688_10_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram66_run96 0 0 3 7 (53025411379165) false).map Grid.toRows)
private def box27688_10_gram66_left : Option (Grid 12) := box27688_10_gram66_leftRows.map Grid.ofRows
private theorem box27688_10_gram66_left_eq : splitChild? row27688Orientation.signs box27688_10_gram66_run96 0 0 3 7 (53025411379165) false = box27688_10_gram66_left := by decide +kernel

private def box27688_10_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram66_run96 0 0 3 7 (53025411379165) true).map Grid.toRows)
private def box27688_10_gram66_right : Option (Grid 12) := box27688_10_gram66_rightRows.map Grid.ofRows
private theorem box27688_10_gram66_right_eq : splitChild? row27688Orientation.signs box27688_10_gram66_run96 0 0 3 7 (53025411379165) true = box27688_10_gram66_right := by decide +kernel

private def box27688_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram66_left.bind (run row27688Orientation.signs 6 0x52b6b573b273527353713270))).map Grid.toRows)
private def box27688_10_gram67_run0 : Option (Grid 12) := box27688_10_gram67_run0Rows.map Grid.ofRows
private theorem box27688_10_gram67_run0_eq : (box27688_10_gram66_left.bind (run row27688Orientation.signs 6 0x52b6b573b273527353713270)) = box27688_10_gram67_run0 := by decide +kernel

private theorem box27688_10_gram67_run : box27688_10_gram66_left.bind (run row27688Orientation.signs 6 0x52b6b573b273527353713270) = box27688_10_gram67_run0 :=
  box27688_10_gram67_run0_eq

def box27688_10_gram67 : Tree 12 := .close 6 0x52b6b573b273527353713270
private theorem box27688_10_gram67_checked : box27688_10_gram67.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram66_left = true :=
  Tree.checkToFrom_close_eq box27688_10_gram67_run (by decide +kernel)

private def box27688_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram66_right.bind (run row27688Orientation.signs 7 0x52b6b573b2735273b56253713270))).map Grid.toRows)
private def box27688_10_gram68_run0 : Option (Grid 12) := box27688_10_gram68_run0Rows.map Grid.ofRows
private theorem box27688_10_gram68_run0_eq : (box27688_10_gram66_right.bind (run row27688Orientation.signs 7 0x52b6b573b2735273b56253713270)) = box27688_10_gram68_run0 := by decide +kernel

private theorem box27688_10_gram68_run : box27688_10_gram66_right.bind (run row27688Orientation.signs 7 0x52b6b573b2735273b56253713270) = box27688_10_gram68_run0 :=
  box27688_10_gram68_run0_eq

def box27688_10_gram68 : Tree 12 := .close 7 0x52b6b573b2735273b56253713270
private theorem box27688_10_gram68_checked : box27688_10_gram68.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram66_right = true :=
  Tree.checkToFrom_close_eq box27688_10_gram68_run (by decide +kernel)

def box27688_10_gram66 : Tree 12 := .split 101 0xb3a952b6b375b26575a3b2735273b5627532b571537170515031a9b03270b3a952b6b375b26575a390a3b2735273b173b073a073b072b5627532b57153717051a9b0b3a952b6b375b26590a3b273b173b073b0727532b571a9b0b3a952b6b26590a3b273b173b073b072a9b0b3a952b6b26590a35273b5715031a9b0b073a073b07252b6b265b27352b6b37575a3b2735273b173b57153713270b375b17575a3b573b173b3a970515031a940a073a4715371705150314031a187b375b17575a381735073537143717031 3 7 (53025411379165) box27688_10_gram67 box27688_10_gram68
private theorem box27688_10_gram66_checked : box27688_10_gram66.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram65_left = true :=
  Tree.checkToFrom_split_eq box27688_10_gram66_run box27688_10_gram66_left_eq box27688_10_gram66_right_eq box27688_10_gram67_checked box27688_10_gram68_checked

private def box27688_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram65_right.bind (run row27688Orientation.signs 32 0x715221b752b621a52185b265b273a27382735273b1732173b5623270b3a952b6b375b26575a3b2735273b571537170513270a940b1a7a18752b6b375b17575a35083b573a0738073a47153717031))).map Grid.toRows)
private def box27688_10_gram69_run0 : Option (Grid 12) := box27688_10_gram69_run0Rows.map Grid.ofRows
private theorem box27688_10_gram69_run0_eq : (box27688_10_gram65_right.bind (run row27688Orientation.signs 32 0x715221b752b621a52185b265b273a27382735273b1732173b5623270b3a952b6b375b26575a3b2735273b571537170513270a940b1a7a18752b6b375b17575a35083b573a0738073a47153717031)) = box27688_10_gram69_run0 := by decide +kernel

private def box27688_10_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram69_run0.bind (run row27688Orientation.signs 7 0x715221b752b621a52185b265b273))).map Grid.toRows)
private def box27688_10_gram69_run32 : Option (Grid 12) := box27688_10_gram69_run32Rows.map Grid.ofRows
private theorem box27688_10_gram69_run32_eq : (box27688_10_gram69_run0.bind (run row27688Orientation.signs 7 0x715221b752b621a52185b265b273)) = box27688_10_gram69_run32 := by decide +kernel

private theorem box27688_10_gram69_run : box27688_10_gram65_right.bind (run row27688Orientation.signs 39 0x715221b752b621a52185b265b273a27382735273b1732173b5623270b3a952b6b375b26575a3b2735273b571537170513270a940b1a7a18752b6b375b17575a35083b573a0738073a47153717031) = box27688_10_gram69_run32 :=
  run_from_eq row27688Orientation.signs 32 7 0x715221b752b621a52185b265b273a27382735273b1732173b5623270b3a952b6b375b26575a3b2735273b571537170513270a940b1a7a18752b6b375b17575a35083b573a0738073a47153717031 box27688_10_gram69_run0_eq (box27688_10_gram69_run32_eq)

def box27688_10_gram69 : Tree 12 := .close 39 0x715221b752b621a52185b265b273a27382735273b1732173b5623270b3a952b6b375b26575a3b2735273b571537170513270a940b1a7a18752b6b375b17575a35083b573a0738073a47153717031
private theorem box27688_10_gram69_checked : box27688_10_gram69.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram65_right = true :=
  Tree.checkToFrom_close_eq box27688_10_gram69_run (by decide +kernel)

def box27688_10_gram65 : Tree 12 := .split 11 0x403143a7a471b3a9b5a775a3a973a173a387a0877031 1 7 (-58365517893412) box27688_10_gram66 box27688_10_gram69
private theorem box27688_10_gram65_checked : box27688_10_gram65.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram59_right = true :=
  Tree.checkToFrom_split_eq box27688_10_gram65_run box27688_10_gram65_left_eq box27688_10_gram65_right_eq box27688_10_gram66_checked box27688_10_gram69_checked

def box27688_10_gram59 : Tree 12 := .split 1 0x5471 3 7 (43485513874193) box27688_10_gram60 box27688_10_gram65
private theorem box27688_10_gram59_checked : box27688_10_gram59.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram58_left = true :=
  Tree.checkToFrom_split_eq box27688_10_gram59_run box27688_10_gram59_left_eq box27688_10_gram59_right_eq box27688_10_gram60_checked box27688_10_gram65_checked

private def box27688_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram58_right.bind (run row27688Orientation.signs 23 0xa08752b6b17597b4217321303210b5a8b4a72173a4712130b871b57185713270b1a7a187b174a174758175417031))).map Grid.toRows)
private def box27688_10_gram70_run0 : Option (Grid 12) := box27688_10_gram70_run0Rows.map Grid.ofRows
private theorem box27688_10_gram70_run0_eq : (box27688_10_gram58_right.bind (run row27688Orientation.signs 23 0xa08752b6b17597b4217321303210b5a8b4a72173a4712130b871b57185713270b1a7a187b174a174758175417031)) = box27688_10_gram70_run0 := by decide +kernel

private theorem box27688_10_gram70_run : box27688_10_gram58_right.bind (run row27688Orientation.signs 23 0xa08752b6b17597b4217321303210b5a8b4a72173a4712130b871b57185713270b1a7a187b174a174758175417031) = box27688_10_gram70_run0 :=
  box27688_10_gram70_run0_eq

private def box27688_10_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram70_run0 0 0 3 7 (43485513874193) false).map Grid.toRows)
private def box27688_10_gram70_left : Option (Grid 12) := box27688_10_gram70_leftRows.map Grid.ofRows
private theorem box27688_10_gram70_left_eq : splitChild? row27688Orientation.signs box27688_10_gram70_run0 0 0 3 7 (43485513874193) false = box27688_10_gram70_left := by decide +kernel

private def box27688_10_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram70_run0 0 0 3 7 (43485513874193) true).map Grid.toRows)
private def box27688_10_gram70_right : Option (Grid 12) := box27688_10_gram70_rightRows.map Grid.ofRows
private theorem box27688_10_gram70_right_eq : splitChild? row27688Orientation.signs box27688_10_gram70_run0 0 0 3 7 (43485513874193) true = box27688_10_gram70_right := by decide +kernel

private def box27688_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram70_left.bind (run row27688Orientation.signs 17 0x52b65273b5625371b27121303210b1a7a187b2657194527391732173537121303210))).map Grid.toRows)
private def box27688_10_gram71_run0 : Option (Grid 12) := box27688_10_gram71_run0Rows.map Grid.ofRows
private theorem box27688_10_gram71_run0_eq : (box27688_10_gram70_left.bind (run row27688Orientation.signs 17 0x52b65273b5625371b27121303210b1a7a187b2657194527391732173537121303210)) = box27688_10_gram71_run0 := by decide +kernel

private theorem box27688_10_gram71_run : box27688_10_gram70_left.bind (run row27688Orientation.signs 17 0x52b65273b5625371b27121303210b1a7a187b2657194527391732173537121303210) = box27688_10_gram71_run0 :=
  box27688_10_gram71_run0_eq

def box27688_10_gram71 : Tree 12 := .close 17 0x52b65273b5625371b27121303210b1a7a187b2657194527391732173537121303210
private theorem box27688_10_gram71_checked : box27688_10_gram71.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram70_left = true :=
  Tree.checkToFrom_close_eq box27688_10_gram71_run (by decide +kernel)

private def box27688_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram70_right.bind (run row27688Orientation.signs 10 0x52b6b27352733210b3a9a3872173b371a9403210))).map Grid.toRows)
private def box27688_10_gram72_run0 : Option (Grid 12) := box27688_10_gram72_run0Rows.map Grid.ofRows
private theorem box27688_10_gram72_run0_eq : (box27688_10_gram70_right.bind (run row27688Orientation.signs 10 0x52b6b27352733210b3a9a3872173b371a9403210)) = box27688_10_gram72_run0 := by decide +kernel

private theorem box27688_10_gram72_run : box27688_10_gram70_right.bind (run row27688Orientation.signs 10 0x52b6b27352733210b3a9a3872173b371a9403210) = box27688_10_gram72_run0 :=
  box27688_10_gram72_run0_eq

def box27688_10_gram72 : Tree 12 := .close 10 0x52b6b27352733210b3a9a3872173b371a9403210
private theorem box27688_10_gram72_checked : box27688_10_gram72.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram70_right = true :=
  Tree.checkToFrom_close_eq box27688_10_gram72_run (by decide +kernel)

def box27688_10_gram70 : Tree 12 := .split 23 0xa08752b6b17597b4217321303210b5a8b4a72173a4712130b871b57185713270b1a7a187b174a174758175417031 3 7 (43485513874193) box27688_10_gram71 box27688_10_gram72
private theorem box27688_10_gram70_checked : box27688_10_gram70.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram58_right = true :=
  Tree.checkToFrom_split_eq box27688_10_gram70_run box27688_10_gram70_left_eq box27688_10_gram70_right_eq box27688_10_gram71_checked box27688_10_gram72_checked

def box27688_10_gram58 : Tree 12 := .split 0 0x0 1 7 (-47045584883691) box27688_10_gram59 box27688_10_gram70
private theorem box27688_10_gram58_checked : box27688_10_gram58.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram57_left = true :=
  Tree.checkToFrom_split_eq box27688_10_gram58_run box27688_10_gram58_left_eq box27688_10_gram58_right_eq box27688_10_gram59_checked box27688_10_gram70_checked

private def box27688_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram57_right.bind (run row27688Orientation.signs 32 0x735232712130321032b721b752b67385b265b7a3b5a375a38573b273527332702150b3a7a387538752b6b3a57385b265b5a375a385735273b173705170315031b3a7a387538752b67385b175b5a3758385735043b5a7b3a743a7a3875387738575a3a387))).map Grid.toRows)
private def box27688_10_gram73_run0 : Option (Grid 12) := box27688_10_gram73_run0Rows.map Grid.ofRows
private theorem box27688_10_gram73_run0_eq : (box27688_10_gram57_right.bind (run row27688Orientation.signs 32 0x735232712130321032b721b752b67385b265b7a3b5a375a38573b273527332702150b3a7a387538752b6b3a57385b265b5a375a385735273b173705170315031b3a7a387538752b67385b175b5a3758385735043b5a7b3a743a7a3875387738575a3a387)) = box27688_10_gram73_run0 := by decide +kernel

private def box27688_10_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram73_run0.bind (run row27688Orientation.signs 18 0x735232712130321032b721b752b67385b265b7a3b5a375a38573b273527332702150b3a7))).map Grid.toRows)
private def box27688_10_gram73_run32 : Option (Grid 12) := box27688_10_gram73_run32Rows.map Grid.ofRows
private theorem box27688_10_gram73_run32_eq : (box27688_10_gram73_run0.bind (run row27688Orientation.signs 18 0x735232712130321032b721b752b67385b265b7a3b5a375a38573b273527332702150b3a7)) = box27688_10_gram73_run32 := by decide +kernel

private theorem box27688_10_gram73_run : box27688_10_gram57_right.bind (run row27688Orientation.signs 50 0x735232712130321032b721b752b67385b265b7a3b5a375a38573b273527332702150b3a7a387538752b6b3a57385b265b5a375a385735273b173705170315031b3a7a387538752b67385b175b5a3758385735043b5a7b3a743a7a3875387738575a3a387) = box27688_10_gram73_run32 :=
  run_from_eq row27688Orientation.signs 32 18 0x735232712130321032b721b752b67385b265b7a3b5a375a38573b273527332702150b3a7a387538752b6b3a57385b265b5a375a385735273b173705170315031b3a7a387538752b67385b175b5a3758385735043b5a7b3a743a7a3875387738575a3a387 box27688_10_gram73_run0_eq (box27688_10_gram73_run32_eq)

def box27688_10_gram73 : Tree 12 := .close 50 0x735232712130321032b721b752b67385b265b7a3b5a375a38573b273527332702150b3a7a387538752b6b3a57385b265b5a375a385735273b173705170315031b3a7a387538752b67385b175b5a3758385735043b5a7b3a743a7a3875387738575a3a387
private theorem box27688_10_gram73_checked : box27688_10_gram73.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram57_right = true :=
  Tree.checkToFrom_close_eq box27688_10_gram73_run (by decide +kernel)

def box27688_10_gram57 : Tree 12 := .split 1 0x7541 3 7 (62565308884137) box27688_10_gram58 box27688_10_gram73
theorem box27688_10_gram57_checked : box27688_10_gram57.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box27688_10_gram57_run box27688_10_gram57_left_eq box27688_10_gram57_right_eq box27688_10_gram58_checked box27688_10_gram73_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
