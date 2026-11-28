module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box14.Bounds

/-! # Gram checks for row 27688 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27688_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram44_right.bind (run row27688Orientation.signs 4 0x43a775a1a471a187))).map Grid.toRows)
private def box27688_14_gram56_run0 : Option (Grid 12) := box27688_14_gram56_run0Rows.map Grid.ofRows
private theorem box27688_14_gram56_run0_eq : (box27688_14_gram44_right.bind (run row27688Orientation.signs 4 0x43a775a1a471a187)) = box27688_14_gram56_run0 := by decide +kernel

private theorem box27688_14_gram56_run : box27688_14_gram44_right.bind (run row27688Orientation.signs 4 0x43a775a1a471a187) = box27688_14_gram56_run0 :=
  box27688_14_gram56_run0_eq

private def box27688_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram56_run0 0 0 3 7 (38169079917459) false).map Grid.toRows)
private def box27688_14_gram56_left : Option (Grid 12) := box27688_14_gram56_leftRows.map Grid.ofRows
private theorem box27688_14_gram56_left_eq : splitChild? row27688Orientation.signs box27688_14_gram56_run0 0 0 3 7 (38169079917459) false = box27688_14_gram56_left := by decide +kernel

private def box27688_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram56_run0 0 0 3 7 (38169079917459) true).map Grid.toRows)
private def box27688_14_gram56_right : Option (Grid 12) := box27688_14_gram56_rightRows.map Grid.ofRows
private theorem box27688_14_gram56_right_eq : splitChild? row27688Orientation.signs box27688_14_gram56_run0 0 0 3 7 (38169079917459) true = box27688_14_gram56_right := by decide +kernel

private def box27688_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram56_left.bind (run row27688Orientation.signs 13 0xb193b371b1a5b193b0a7a387a187a087b5738173914343717031))).map Grid.toRows)
private def box27688_14_gram57_run0 : Option (Grid 12) := box27688_14_gram57_run0Rows.map Grid.ofRows
private theorem box27688_14_gram57_run0_eq : (box27688_14_gram56_left.bind (run row27688Orientation.signs 13 0xb193b371b1a5b193b0a7a387a187a087b5738173914343717031)) = box27688_14_gram57_run0 := by decide +kernel

private theorem box27688_14_gram57_run : box27688_14_gram56_left.bind (run row27688Orientation.signs 13 0xb193b371b1a5b193b0a7a387a187a087b5738173914343717031) = box27688_14_gram57_run0 :=
  box27688_14_gram57_run0_eq

private def box27688_14_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram57_run0 0 0 1 7 (-77435648440010) false).map Grid.toRows)
private def box27688_14_gram57_left : Option (Grid 12) := box27688_14_gram57_leftRows.map Grid.ofRows
private theorem box27688_14_gram57_left_eq : splitChild? row27688Orientation.signs box27688_14_gram57_run0 0 0 1 7 (-77435648440010) false = box27688_14_gram57_left := by decide +kernel

private def box27688_14_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram57_run0 0 0 1 7 (-77435648440010) true).map Grid.toRows)
private def box27688_14_gram57_right : Option (Grid 12) := box27688_14_gram57_rightRows.map Grid.ofRows
private theorem box27688_14_gram57_right_eq : splitChild? row27688Orientation.signs box27688_14_gram57_run0 0 0 1 7 (-77435648440010) true = box27688_14_gram57_right := by decide +kernel

private def box27688_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram57_left.bind (run row27688Orientation.signs 32 0xb394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b490b394b073b371b490b193b073b371b394b193b490b073b3719140b1a5904375a1b5714031a18797b4b493b1938173914375a1b37143717031))).map Grid.toRows)
private def box27688_14_gram58_run0 : Option (Grid 12) := box27688_14_gram58_run0Rows.map Grid.ofRows
private theorem box27688_14_gram58_run0_eq : (box27688_14_gram57_left.bind (run row27688Orientation.signs 32 0xb394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b490b394b073b371b490b193b073b371b394b193b490b073b3719140b1a5904375a1b5714031a18797b4b493b1938173914375a1b37143717031)) = box27688_14_gram58_run0 := by decide +kernel

private def box27688_14_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram58_run0.bind (run row27688Orientation.signs 20 0xb394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b371b490))).map Grid.toRows)
private def box27688_14_gram58_run32 : Option (Grid 12) := box27688_14_gram58_run32Rows.map Grid.ofRows
private theorem box27688_14_gram58_run32_eq : (box27688_14_gram58_run0.bind (run row27688Orientation.signs 20 0xb394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b371b490)) = box27688_14_gram58_run32 := by decide +kernel

private theorem box27688_14_gram58_run : box27688_14_gram57_left.bind (run row27688Orientation.signs 52 0xb394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b490b394b073b371b490b193b073b371b394b193b490b073b3719140b1a5904375a1b5714031a18797b4b493b1938173914375a1b37143717031) = box27688_14_gram58_run32 :=
  run_from_eq row27688Orientation.signs 32 20 0xb394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b490b394b073b371b490b193b073b371b394b193b490b073b3719140b1a5904375a1b5714031a18797b4b493b1938173914375a1b37143717031 box27688_14_gram58_run0_eq (box27688_14_gram58_run32_eq)

private def box27688_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram58_run32 0 0 3 7 (33473721088084) false).map Grid.toRows)
private def box27688_14_gram58_left : Option (Grid 12) := box27688_14_gram58_leftRows.map Grid.ofRows
private theorem box27688_14_gram58_left_eq : splitChild? row27688Orientation.signs box27688_14_gram58_run32 0 0 3 7 (33473721088084) false = box27688_14_gram58_left := by decide +kernel

private def box27688_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram58_run32 0 0 3 7 (33473721088084) true).map Grid.toRows)
private def box27688_14_gram58_right : Option (Grid 12) := box27688_14_gram58_rightRows.map Grid.ofRows
private theorem box27688_14_gram58_right_eq : splitChild? row27688Orientation.signs box27688_14_gram58_run32 0 0 3 7 (33473721088084) true = box27688_14_gram58_right := by decide +kernel

private def box27688_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram58_left.bind (run row27688Orientation.signs 32 0x71a57532537152b6b27352737532b571b3715371752152b6b394b193b273527375a1b571b371b4909140b1a5b39475a3b193a1732173b073904375a1b3714031b49032709140a387a187b1a5b394b193a1738173b07391439043b571b371a371537143717031b490))).map Grid.toRows)
private def box27688_14_gram59_run0 : Option (Grid 12) := box27688_14_gram59_run0Rows.map Grid.ofRows
private theorem box27688_14_gram59_run0_eq : (box27688_14_gram58_left.bind (run row27688Orientation.signs 32 0x71a57532537152b6b27352737532b571b3715371752152b6b394b193b273527375a1b571b371b4909140b1a5b39475a3b193a1732173b073904375a1b3714031b49032709140a387a187b1a5b394b193a1738173b07391439043b571b371a371537143717031b490)) = box27688_14_gram59_run0 := by decide +kernel

private def box27688_14_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram59_run0.bind (run row27688Orientation.signs 20 0x71a57532537152b6b27352737532b571b3715371752152b6b394b193b273527375a1b571b371b490))).map Grid.toRows)
private def box27688_14_gram59_run32 : Option (Grid 12) := box27688_14_gram59_run32Rows.map Grid.ofRows
private theorem box27688_14_gram59_run32_eq : (box27688_14_gram59_run0.bind (run row27688Orientation.signs 20 0x71a57532537152b6b27352737532b571b3715371752152b6b394b193b273527375a1b571b371b490)) = box27688_14_gram59_run32 := by decide +kernel

private theorem box27688_14_gram59_run : box27688_14_gram58_left.bind (run row27688Orientation.signs 52 0x71a57532537152b6b27352737532b571b3715371752152b6b394b193b273527375a1b571b371b4909140b1a5b39475a3b193a1732173b073904375a1b3714031b49032709140a387a187b1a5b394b193a1738173b07391439043b571b371a371537143717031b490) = box27688_14_gram59_run32 :=
  run_from_eq row27688Orientation.signs 32 20 0x71a57532537152b6b27352737532b571b3715371752152b6b394b193b273527375a1b571b371b4909140b1a5b39475a3b193a1732173b073904375a1b3714031b49032709140a387a187b1a5b394b193a1738173b07391439043b571b371a371537143717031b490 box27688_14_gram59_run0_eq (box27688_14_gram59_run32_eq)

def box27688_14_gram59 : Tree 12 := .close 52 0x71a57532537152b6b27352737532b571b3715371752152b6b394b193b273527375a1b571b371b4909140b1a5b39475a3b193a1732173b073904375a1b3714031b49032709140a387a187b1a5b394b193a1738173b07391439043b571b371a371537143717031b490
private theorem box27688_14_gram59_checked : box27688_14_gram59.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram58_left = true :=
  Tree.checkToFrom_close_eq box27688_14_gram59_run (by decide +kernel)

private def box27688_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram58_right.bind (run row27688Orientation.signs 32 0x217575a353a2a35275325371752152b675a3b2735273b571b3715371b39775a3b193b371537197409140b1a5b39475a3a273a173217390434031b4903270a387b0739143904343717031))).map Grid.toRows)
private def box27688_14_gram60_run0 : Option (Grid 12) := box27688_14_gram60_run0Rows.map Grid.ofRows
private theorem box27688_14_gram60_run0_eq : (box27688_14_gram58_right.bind (run row27688Orientation.signs 32 0x217575a353a2a35275325371752152b675a3b2735273b571b3715371b39775a3b193b371537197409140b1a5b39475a3a273a173217390434031b4903270a387b0739143904343717031)) = box27688_14_gram60_run0 := by decide +kernel

private def box27688_14_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram60_run0.bind (run row27688Orientation.signs 5 0x217575a353a2a3527532))).map Grid.toRows)
private def box27688_14_gram60_run32 : Option (Grid 12) := box27688_14_gram60_run32Rows.map Grid.ofRows
private theorem box27688_14_gram60_run32_eq : (box27688_14_gram60_run0.bind (run row27688Orientation.signs 5 0x217575a353a2a3527532)) = box27688_14_gram60_run32 := by decide +kernel

private theorem box27688_14_gram60_run : box27688_14_gram58_right.bind (run row27688Orientation.signs 37 0x217575a353a2a35275325371752152b675a3b2735273b571b3715371b39775a3b193b371537197409140b1a5b39475a3a273a173217390434031b4903270a387b0739143904343717031) = box27688_14_gram60_run32 :=
  run_from_eq row27688Orientation.signs 32 5 0x217575a353a2a35275325371752152b675a3b2735273b571b3715371b39775a3b193b371537197409140b1a5b39475a3a273a173217390434031b4903270a387b0739143904343717031 box27688_14_gram60_run0_eq (box27688_14_gram60_run32_eq)

def box27688_14_gram60 : Tree 12 := .close 37 0x217575a353a2a35275325371752152b675a3b2735273b571b3715371b39775a3b193b371537197409140b1a5b39475a3a273a173217390434031b4903270a387b0739143904343717031
private theorem box27688_14_gram60_checked : box27688_14_gram60.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram58_right = true :=
  Tree.checkToFrom_close_eq box27688_14_gram60_run (by decide +kernel)

def box27688_14_gram58 : Tree 12 := .split 52 0xb394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b490b394b073b371b490b193b073b371b394b193b490b073b3719140b1a5904375a1b5714031a18797b4b493b1938173914375a1b37143717031 3 7 (33473721088084) box27688_14_gram59 box27688_14_gram60
private theorem box27688_14_gram58_checked : box27688_14_gram58.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram57_left = true :=
  Tree.checkToFrom_split_eq box27688_14_gram58_run box27688_14_gram58_left_eq box27688_14_gram58_right_eq box27688_14_gram59_checked box27688_14_gram60_checked

private def box27688_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram57_right.bind (run row27688Orientation.signs 32 0xb394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b490b394b073b371b490b193b073b371b394b1935371b4909140b1a5b073904375a1b571b3714031a187b1a5b493b193a173817391437581b37143717031))).map Grid.toRows)
private def box27688_14_gram61_run0 : Option (Grid 12) := box27688_14_gram61_run0Rows.map Grid.ofRows
private theorem box27688_14_gram61_run0_eq : (box27688_14_gram57_right.bind (run row27688Orientation.signs 32 0xb394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b490b394b073b371b490b193b073b371b394b1935371b4909140b1a5b073904375a1b571b3714031a187b1a5b493b193a173817391437581b37143717031)) = box27688_14_gram61_run0 := by decide +kernel

private def box27688_14_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram61_run0.bind (run row27688Orientation.signs 32 0xb394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193))).map Grid.toRows)
private def box27688_14_gram61_run32 : Option (Grid 12) := box27688_14_gram61_run32Rows.map Grid.ofRows
private theorem box27688_14_gram61_run32_eq : (box27688_14_gram61_run0.bind (run row27688Orientation.signs 32 0xb394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193)) = box27688_14_gram61_run32 := by decide +kernel

private theorem box27688_14_gram61_run : box27688_14_gram57_right.bind (run row27688Orientation.signs 64 0xb394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b490b394b073b371b490b193b073b371b394b1935371b4909140b1a5b073904375a1b571b3714031a187b1a5b493b193a173817391437581b37143717031) = box27688_14_gram61_run32 :=
  run_from_eq row27688Orientation.signs 32 32 0xb394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b490b394b073b371b490b193b073b371b394b1935371b4909140b1a5b073904375a1b571b3714031a187b1a5b493b193a173817391437581b37143717031 box27688_14_gram61_run0_eq (box27688_14_gram61_run32_eq)

private def box27688_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram61_run32 0 0 3 7 (33473721088084) false).map Grid.toRows)
private def box27688_14_gram61_left : Option (Grid 12) := box27688_14_gram61_leftRows.map Grid.ofRows
private theorem box27688_14_gram61_left_eq : splitChild? row27688Orientation.signs box27688_14_gram61_run32 0 0 3 7 (33473721088084) false = box27688_14_gram61_left := by decide +kernel

private def box27688_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram61_run32 0 0 3 7 (33473721088084) true).map Grid.toRows)
private def box27688_14_gram61_right : Option (Grid 12) := box27688_14_gram61_rightRows.map Grid.ofRows
private theorem box27688_14_gram61_right_eq : splitChild? row27688Orientation.signs box27688_14_gram61_run32 0 0 3 7 (33473721088084) true = box27688_14_gram61_right := by decide +kernel

private def box27688_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram61_left.bind (run row27688Orientation.signs 32 0xa25152b621a5a175b573b2735273753275a1b3715371a28752b6b1a5b39475a3b2738273a173217375a1b571b49082703270a387a187b394b1938173b073807391439043b37143717031))).map Grid.toRows)
private def box27688_14_gram62_run0 : Option (Grid 12) := box27688_14_gram62_run0Rows.map Grid.ofRows
private theorem box27688_14_gram62_run0_eq : (box27688_14_gram61_left.bind (run row27688Orientation.signs 32 0xa25152b621a5a175b573b2735273753275a1b3715371a28752b6b1a5b39475a3b2738273a173217375a1b571b49082703270a387a187b394b1938173b073807391439043b37143717031)) = box27688_14_gram62_run0 := by decide +kernel

private def box27688_14_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram62_run0.bind (run row27688Orientation.signs 5 0xa25152b621a5a175b573))).map Grid.toRows)
private def box27688_14_gram62_run32 : Option (Grid 12) := box27688_14_gram62_run32Rows.map Grid.ofRows
private theorem box27688_14_gram62_run32_eq : (box27688_14_gram62_run0.bind (run row27688Orientation.signs 5 0xa25152b621a5a175b573)) = box27688_14_gram62_run32 := by decide +kernel

private theorem box27688_14_gram62_run : box27688_14_gram61_left.bind (run row27688Orientation.signs 37 0xa25152b621a5a175b573b2735273753275a1b3715371a28752b6b1a5b39475a3b2738273a173217375a1b571b49082703270a387a187b394b1938173b073807391439043b37143717031) = box27688_14_gram62_run32 :=
  run_from_eq row27688Orientation.signs 32 5 0xa25152b621a5a175b573b2735273753275a1b3715371a28752b6b1a5b39475a3b2738273a173217375a1b571b49082703270a387a187b394b1938173b073807391439043b37143717031 box27688_14_gram62_run0_eq (box27688_14_gram62_run32_eq)

def box27688_14_gram62 : Tree 12 := .close 37 0xa25152b621a5a175b573b2735273753275a1b3715371a28752b6b1a5b39475a3b2738273a173217375a1b571b49082703270a387a187b394b1938173b073807391439043b37143717031
private theorem box27688_14_gram62_checked : box27688_14_gram62.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram61_left = true :=
  Tree.checkToFrom_close_eq box27688_14_gram62_run (by decide +kernel)

private def box27688_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram61_right.bind (run row27688Orientation.signs 32 0x75a35372a3527532537152b675a3b27352737532b571b371537152b6b1a5b39475a352a3b193b273a273a1737532b571b371b4903270a38752b6b1a5b394b193b2735273a173b07391439043b571b37143717031b4903270))).map Grid.toRows)
private def box27688_14_gram63_run0 : Option (Grid 12) := box27688_14_gram63_run0Rows.map Grid.ofRows
private theorem box27688_14_gram63_run0_eq : (box27688_14_gram61_right.bind (run row27688Orientation.signs 32 0x75a35372a3527532537152b675a3b27352737532b571b371537152b6b1a5b39475a352a3b193b273a273a1737532b571b371b4903270a38752b6b1a5b394b193b2735273a173b07391439043b571b37143717031b4903270)) = box27688_14_gram63_run0 := by decide +kernel

private def box27688_14_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram63_run0.bind (run row27688Orientation.signs 12 0x75a35372a3527532537152b675a3b27352737532b571b371))).map Grid.toRows)
private def box27688_14_gram63_run32 : Option (Grid 12) := box27688_14_gram63_run32Rows.map Grid.ofRows
private theorem box27688_14_gram63_run32_eq : (box27688_14_gram63_run0.bind (run row27688Orientation.signs 12 0x75a35372a3527532537152b675a3b27352737532b571b371)) = box27688_14_gram63_run32 := by decide +kernel

private theorem box27688_14_gram63_run : box27688_14_gram61_right.bind (run row27688Orientation.signs 44 0x75a35372a3527532537152b675a3b27352737532b571b371537152b6b1a5b39475a352a3b193b273a273a1737532b571b371b4903270a38752b6b1a5b394b193b2735273a173b07391439043b571b37143717031b4903270) = box27688_14_gram63_run32 :=
  run_from_eq row27688Orientation.signs 32 12 0x75a35372a3527532537152b675a3b27352737532b571b371537152b6b1a5b39475a352a3b193b273a273a1737532b571b371b4903270a38752b6b1a5b394b193b2735273a173b07391439043b571b37143717031b4903270 box27688_14_gram63_run0_eq (box27688_14_gram63_run32_eq)

def box27688_14_gram63 : Tree 12 := .close 44 0x75a35372a3527532537152b675a3b27352737532b571b371537152b6b1a5b39475a352a3b193b273a273a1737532b571b371b4903270a38752b6b1a5b394b193b2735273a173b07391439043b571b37143717031b4903270
private theorem box27688_14_gram63_checked : box27688_14_gram63.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram61_right = true :=
  Tree.checkToFrom_close_eq box27688_14_gram63_run (by decide +kernel)

def box27688_14_gram61 : Tree 12 := .split 64 0xb394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b371b490b394b193b073b490b394b073b371b490b193b073b371b394b1935371b4909140b1a5b073904375a1b571b3714031a187b1a5b493b193a173817391437581b37143717031 3 7 (33473721088084) box27688_14_gram62 box27688_14_gram63
private theorem box27688_14_gram61_checked : box27688_14_gram61.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram57_right = true :=
  Tree.checkToFrom_split_eq box27688_14_gram61_run box27688_14_gram61_left_eq box27688_14_gram61_right_eq box27688_14_gram62_checked box27688_14_gram63_checked

def box27688_14_gram57 : Tree 12 := .split 13 0xb193b371b1a5b193b0a7a387a187a087b5738173914343717031 1 7 (-77435648440010) box27688_14_gram58 box27688_14_gram61
private theorem box27688_14_gram57_checked : box27688_14_gram57.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram56_left = true :=
  Tree.checkToFrom_split_eq box27688_14_gram57_run box27688_14_gram57_left_eq box27688_14_gram57_right_eq box27688_14_gram58_checked box27688_14_gram61_checked

private def box27688_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram56_right.bind (run row27688Orientation.signs 23 0xb3a9b1a5b573b173a940b3a9b1a5b37598a375a3a973b573a173a07375a1a4714031a387a187a087817343717031))).map Grid.toRows)
private def box27688_14_gram64_run0 : Option (Grid 12) := box27688_14_gram64_run0Rows.map Grid.ofRows
private theorem box27688_14_gram64_run0_eq : (box27688_14_gram56_right.bind (run row27688Orientation.signs 23 0xb3a9b1a5b573b173a940b3a9b1a5b37598a375a3a973b573a173a07375a1a4714031a387a187a087817343717031)) = box27688_14_gram64_run0 := by decide +kernel

private theorem box27688_14_gram64_run : box27688_14_gram56_right.bind (run row27688Orientation.signs 23 0xb3a9b1a5b573b173a940b3a9b1a5b37598a375a3a973b573a173a07375a1a4714031a387a187a087817343717031) = box27688_14_gram64_run0 :=
  box27688_14_gram64_run0_eq

private def box27688_14_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram64_run0 0 0 1 7 (-77435648440010) false).map Grid.toRows)
private def box27688_14_gram64_left : Option (Grid 12) := box27688_14_gram64_leftRows.map Grid.ofRows
private theorem box27688_14_gram64_left_eq : splitChild? row27688Orientation.signs box27688_14_gram64_run0 0 0 1 7 (-77435648440010) false = box27688_14_gram64_left := by decide +kernel

private def box27688_14_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram64_run0 0 0 1 7 (-77435648440010) true).map Grid.toRows)
private def box27688_14_gram64_right : Option (Grid 12) := box27688_14_gram64_rightRows.map Grid.ofRows
private theorem box27688_14_gram64_right_eq : splitChild? row27688Orientation.signs box27688_14_gram64_run0 0 0 1 7 (-77435648440010) true = box27688_14_gram64_right := by decide +kernel

private def box27688_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram64_left.bind (run row27688Orientation.signs 20 0xa940b3a99043b571a4714031a940a187b1a575a3b193a1738173a07391439043b371537143717031))).map Grid.toRows)
private def box27688_14_gram65_run0 : Option (Grid 12) := box27688_14_gram65_run0Rows.map Grid.ofRows
private theorem box27688_14_gram65_run0_eq : (box27688_14_gram64_left.bind (run row27688Orientation.signs 20 0xa940b3a99043b571a4714031a940a187b1a575a3b193a1738173a07391439043b371537143717031)) = box27688_14_gram65_run0 := by decide +kernel

private theorem box27688_14_gram65_run : box27688_14_gram64_left.bind (run row27688Orientation.signs 20 0xa940b3a99043b571a4714031a940a187b1a575a3b193a1738173a07391439043b371537143717031) = box27688_14_gram65_run0 :=
  box27688_14_gram65_run0_eq

private def box27688_14_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram65_run0 0 0 3 7 (42864438746833) false).map Grid.toRows)
private def box27688_14_gram65_left : Option (Grid 12) := box27688_14_gram65_leftRows.map Grid.ofRows
private theorem box27688_14_gram65_left_eq : splitChild? row27688Orientation.signs box27688_14_gram65_run0 0 0 3 7 (42864438746833) false = box27688_14_gram65_left := by decide +kernel

private def box27688_14_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram65_run0 0 0 3 7 (42864438746833) true).map Grid.toRows)
private def box27688_14_gram65_right : Option (Grid 12) := box27688_14_gram65_rightRows.map Grid.ofRows
private theorem box27688_14_gram65_right_eq : splitChild? row27688Orientation.signs box27688_14_gram65_run0 0 0 3 7 (42864438746833) true = box27688_14_gram65_right := by decide +kernel

private def box27688_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram65_left.bind (run row27688Orientation.signs 18 0x52b6b573b2735273b371537132a0b397b1a575a3a173a073537132709740a38797317031))).map Grid.toRows)
private def box27688_14_gram66_run0 : Option (Grid 12) := box27688_14_gram66_run0Rows.map Grid.ofRows
private theorem box27688_14_gram66_run0_eq : (box27688_14_gram65_left.bind (run row27688Orientation.signs 18 0x52b6b573b2735273b371537132a0b397b1a575a3a173a073537132709740a38797317031)) = box27688_14_gram66_run0 := by decide +kernel

private theorem box27688_14_gram66_run : box27688_14_gram65_left.bind (run row27688Orientation.signs 18 0x52b6b573b2735273b371537132a0b397b1a575a3a173a073537132709740a38797317031) = box27688_14_gram66_run0 :=
  box27688_14_gram66_run0_eq

def box27688_14_gram66 : Tree 12 := .close 18 0x52b6b573b2735273b371537132a0b397b1a575a3a173a073537132709740a38797317031
private theorem box27688_14_gram66_checked : box27688_14_gram66.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram65_left = true :=
  Tree.checkToFrom_close_eq box27688_14_gram66_run (by decide +kernel)

private def box27688_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram65_right.bind (run row27688Orientation.signs 26 0x7152753252b6b5a375a352a3b273a2732173b371537132a03270b3a9a387a087b1a575a3b193a17380739143b371537143717031))).map Grid.toRows)
private def box27688_14_gram67_run0 : Option (Grid 12) := box27688_14_gram67_run0Rows.map Grid.ofRows
private theorem box27688_14_gram67_run0_eq : (box27688_14_gram65_right.bind (run row27688Orientation.signs 26 0x7152753252b6b5a375a352a3b273a2732173b371537132a03270b3a9a387a087b1a575a3b193a17380739143b371537143717031)) = box27688_14_gram67_run0 := by decide +kernel

private theorem box27688_14_gram67_run : box27688_14_gram65_right.bind (run row27688Orientation.signs 26 0x7152753252b6b5a375a352a3b273a2732173b371537132a03270b3a9a387a087b1a575a3b193a17380739143b371537143717031) = box27688_14_gram67_run0 :=
  box27688_14_gram67_run0_eq

def box27688_14_gram67 : Tree 12 := .close 26 0x7152753252b6b5a375a352a3b273a2732173b371537132a03270b3a9a387a087b1a575a3b193a17380739143b371537143717031
private theorem box27688_14_gram67_checked : box27688_14_gram67.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram65_right = true :=
  Tree.checkToFrom_close_eq box27688_14_gram67_run (by decide +kernel)

def box27688_14_gram65 : Tree 12 := .split 20 0xa940b3a99043b571a4714031a940a187b1a575a3b193a1738173a07391439043b371537143717031 3 7 (42864438746833) box27688_14_gram66 box27688_14_gram67
private theorem box27688_14_gram65_checked : box27688_14_gram65.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram64_left = true :=
  Tree.checkToFrom_split_eq box27688_14_gram65_run box27688_14_gram65_left_eq box27688_14_gram65_right_eq box27688_14_gram66_checked box27688_14_gram67_checked

private def box27688_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram64_right.bind (run row27688Orientation.signs 32 0x763063b770b6b076b394b07360736072763276b1b761b341b49063b9b3a9b176b07661a5b193a673b0726072763276b19671b3716371b261a9b063b9b1766175b073b07276329671b26163b9617576329671762163b961759673635276329671762163b952b696856185b5719571b3718621615252b6b1a575a3b193b2735273b571b3715371b3a9b1a575a3b19398738653b571b37153719741a94097409140b3a9b1a575a3b19382732173904363728671b571a471b3715371974140313270a940a187b1a575a3b193b573a1738173a07391439043a471b371537143717031))).map Grid.toRows)
private def box27688_14_gram68_run0 : Option (Grid 12) := box27688_14_gram68_run0Rows.map Grid.ofRows
private theorem box27688_14_gram68_run0_eq : (box27688_14_gram64_right.bind (run row27688Orientation.signs 32 0x763063b770b6b076b394b07360736072763276b1b761b341b49063b9b3a9b176b07661a5b193a673b0726072763276b19671b3716371b261a9b063b9b1766175b073b07276329671b26163b9617576329671762163b961759673635276329671762163b952b696856185b5719571b3718621615252b6b1a575a3b193b2735273b571b3715371b3a9b1a575a3b19398738653b571b37153719741a94097409140b3a9b1a575a3b19382732173904363728671b571a471b3715371974140313270a940a187b1a575a3b193b573a1738173a07391439043a471b371537143717031)) = box27688_14_gram68_run0 := by decide +kernel

private def box27688_14_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram68_run0.bind (run row27688Orientation.signs 32 0x763063b770b6b076b394b07360736072763276b1b761b341b49063b9b3a9b176b07661a5b193a673b0726072763276b19671b3716371b261a9b063b9b1766175b073b07276329671b26163b9617576329671762163b961759673635276329671762163b952b696856185b5719571b3718621615252b6b1a575a3b193b2735273b571b3715371b3a9b1a575a3b19398738653b571b37153719741a94097409140))).map Grid.toRows)
private def box27688_14_gram68_run32 : Option (Grid 12) := box27688_14_gram68_run32Rows.map Grid.ofRows
private theorem box27688_14_gram68_run32_eq : (box27688_14_gram68_run0.bind (run row27688Orientation.signs 32 0x763063b770b6b076b394b07360736072763276b1b761b341b49063b9b3a9b176b07661a5b193a673b0726072763276b19671b3716371b261a9b063b9b1766175b073b07276329671b26163b9617576329671762163b961759673635276329671762163b952b696856185b5719571b3718621615252b6b1a575a3b193b2735273b571b3715371b3a9b1a575a3b19398738653b571b37153719741a94097409140)) = box27688_14_gram68_run32 := by decide +kernel

private def box27688_14_gram68_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram68_run32.bind (run row27688Orientation.signs 32 0x763063b770b6b076b394b07360736072763276b1b761b341b49063b9b3a9b176b07661a5b193a673b0726072763276b19671b3716371b261a9b063b9b1766175b073b07276329671b26163b9617576329671762163b961759673635276329671))).map Grid.toRows)
private def box27688_14_gram68_run64 : Option (Grid 12) := box27688_14_gram68_run64Rows.map Grid.ofRows
private theorem box27688_14_gram68_run64_eq : (box27688_14_gram68_run32.bind (run row27688Orientation.signs 32 0x763063b770b6b076b394b07360736072763276b1b761b341b49063b9b3a9b176b07661a5b193a673b0726072763276b19671b3716371b261a9b063b9b1766175b073b07276329671b26163b9617576329671762163b961759673635276329671)) = box27688_14_gram68_run64 := by decide +kernel

private def box27688_14_gram68_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram68_run64.bind (run row27688Orientation.signs 16 0x763063b770b6b076b394b07360736072763276b1b761b341b49063b9b3a9b176))).map Grid.toRows)
private def box27688_14_gram68_run96 : Option (Grid 12) := box27688_14_gram68_run96Rows.map Grid.ofRows
private theorem box27688_14_gram68_run96_eq : (box27688_14_gram68_run64.bind (run row27688Orientation.signs 16 0x763063b770b6b076b394b07360736072763276b1b761b341b49063b9b3a9b176)) = box27688_14_gram68_run96 := by decide +kernel

private theorem box27688_14_gram68_run : box27688_14_gram64_right.bind (run row27688Orientation.signs 112 0x763063b770b6b076b394b07360736072763276b1b761b341b49063b9b3a9b176b07661a5b193a673b0726072763276b19671b3716371b261a9b063b9b1766175b073b07276329671b26163b9617576329671762163b961759673635276329671762163b952b696856185b5719571b3718621615252b6b1a575a3b193b2735273b571b3715371b3a9b1a575a3b19398738653b571b37153719741a94097409140b3a9b1a575a3b19382732173904363728671b571a471b3715371974140313270a940a187b1a575a3b193b573a1738173a07391439043a471b371537143717031) = box27688_14_gram68_run96 :=
  run_from_eq row27688Orientation.signs 32 80 0x763063b770b6b076b394b07360736072763276b1b761b341b49063b9b3a9b176b07661a5b193a673b0726072763276b19671b3716371b261a9b063b9b1766175b073b07276329671b26163b9617576329671762163b961759673635276329671762163b952b696856185b5719571b3718621615252b6b1a575a3b193b2735273b571b3715371b3a9b1a575a3b19398738653b571b37153719741a94097409140b3a9b1a575a3b19382732173904363728671b571a471b3715371974140313270a940a187b1a575a3b193b573a1738173a07391439043a471b371537143717031 box27688_14_gram68_run0_eq (run_from_eq row27688Orientation.signs 32 48 0x763063b770b6b076b394b07360736072763276b1b761b341b49063b9b3a9b176b07661a5b193a673b0726072763276b19671b3716371b261a9b063b9b1766175b073b07276329671b26163b9617576329671762163b961759673635276329671762163b952b696856185b5719571b3718621615252b6b1a575a3b193b2735273b571b3715371b3a9b1a575a3b19398738653b571b37153719741a94097409140 box27688_14_gram68_run32_eq (run_from_eq row27688Orientation.signs 32 16 0x763063b770b6b076b394b07360736072763276b1b761b341b49063b9b3a9b176b07661a5b193a673b0726072763276b19671b3716371b261a9b063b9b1766175b073b07276329671b26163b9617576329671762163b961759673635276329671 box27688_14_gram68_run64_eq (box27688_14_gram68_run96_eq)))

def box27688_14_gram68 : Tree 12 := .close 112 0x763063b770b6b076b394b07360736072763276b1b761b341b49063b9b3a9b176b07661a5b193a673b0726072763276b19671b3716371b261a9b063b9b1766175b073b07276329671b26163b9617576329671762163b961759673635276329671762163b952b696856185b5719571b3718621615252b6b1a575a3b193b2735273b571b3715371b3a9b1a575a3b19398738653b571b37153719741a94097409140b3a9b1a575a3b19382732173904363728671b571a471b3715371974140313270a940a187b1a575a3b193b573a1738173a07391439043a471b371537143717031
private theorem box27688_14_gram68_checked : box27688_14_gram68.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram64_right = true :=
  Tree.checkToFrom_close_eq box27688_14_gram68_run (by decide +kernel)

def box27688_14_gram64 : Tree 12 := .split 23 0xb3a9b1a5b573b173a940b3a9b1a5b37598a375a3a973b573a173a07375a1a4714031a387a187a087817343717031 1 7 (-77435648440010) box27688_14_gram65 box27688_14_gram68
private theorem box27688_14_gram64_checked : box27688_14_gram64.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram56_right = true :=
  Tree.checkToFrom_split_eq box27688_14_gram64_run box27688_14_gram64_left_eq box27688_14_gram64_right_eq box27688_14_gram65_checked box27688_14_gram68_checked

def box27688_14_gram56 : Tree 12 := .split 4 0x43a775a1a471a187 3 7 (38169079917459) box27688_14_gram57 box27688_14_gram64
theorem box27688_14_gram56_checked : box27688_14_gram56.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram44_right = true :=
  Tree.checkToFrom_split_eq box27688_14_gram56_run box27688_14_gram56_left_eq box27688_14_gram56_right_eq box27688_14_gram57_checked box27688_14_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
