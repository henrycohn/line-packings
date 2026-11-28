module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.Bounds

/-! # Gram checks for row 18909 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram1_left.bind (run row18909Orientation.signs 3 0x639791539531))).map Grid.toRows)
private def box18909_8_gram2_run0 : Option (Grid 12) := box18909_8_gram2_run0Rows.map Grid.ofRows
private theorem box18909_8_gram2_run0_eq : (box18909_8_gram1_left.bind (run row18909Orientation.signs 3 0x639791539531)) = box18909_8_gram2_run0 := by decide +kernel

private theorem box18909_8_gram2_run : box18909_8_gram1_left.bind (run row18909Orientation.signs 3 0x639791539531) = box18909_8_gram2_run0 :=
  box18909_8_gram2_run0_eq

private def box18909_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram2_run0 0 0 1 9 (67073082369862) false).map Grid.toRows)
private def box18909_8_gram2_left : Option (Grid 12) := box18909_8_gram2_leftRows.map Grid.ofRows
private theorem box18909_8_gram2_left_eq : splitChild? row18909Orientation.signs box18909_8_gram2_run0 0 0 1 9 (67073082369862) false = box18909_8_gram2_left := by decide +kernel

private def box18909_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram2_run0 0 0 1 9 (67073082369862) true).map Grid.toRows)
private def box18909_8_gram2_right : Option (Grid 12) := box18909_8_gram2_rightRows.map Grid.ofRows
private theorem box18909_8_gram2_right_eq : splitChild? row18909Orientation.signs box18909_8_gram2_run0 0 0 1 9 (67073082369862) true = box18909_8_gram2_right := by decide +kernel

private theorem box18909_8_gram3_run : box18909_8_gram2_left.bind (run row18909Orientation.signs 0 0x0) = box18909_8_gram2_left :=
  run_from_zero row18909Orientation.signs 0 box18909_8_gram2_left

private def box18909_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram2_left 0 0 5 9 (16887837522374) false).map Grid.toRows)
private def box18909_8_gram3_left : Option (Grid 12) := box18909_8_gram3_leftRows.map Grid.ofRows
private theorem box18909_8_gram3_left_eq : splitChild? row18909Orientation.signs box18909_8_gram2_left 0 0 5 9 (16887837522374) false = box18909_8_gram3_left := by decide +kernel

private def box18909_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram2_left 0 0 5 9 (16887837522374) true).map Grid.toRows)
private def box18909_8_gram3_right : Option (Grid 12) := box18909_8_gram3_rightRows.map Grid.ofRows
private theorem box18909_8_gram3_right_eq : splitChild? row18909Orientation.signs box18909_8_gram2_left 0 0 5 9 (16887837522374) true = box18909_8_gram3_right := by decide +kernel

private def box18909_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram3_left.bind (run row18909Orientation.signs 3 0x503153919351))).map Grid.toRows)
private def box18909_8_gram4_run0 : Option (Grid 12) := box18909_8_gram4_run0Rows.map Grid.ofRows
private theorem box18909_8_gram4_run0_eq : (box18909_8_gram3_left.bind (run row18909Orientation.signs 3 0x503153919351)) = box18909_8_gram4_run0 := by decide +kernel

private theorem box18909_8_gram4_run : box18909_8_gram3_left.bind (run row18909Orientation.signs 3 0x503153919351) = box18909_8_gram4_run0 :=
  box18909_8_gram4_run0_eq

private def box18909_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram4_run0 0 0 5 9 (-5235317158711) false).map Grid.toRows)
private def box18909_8_gram4_left : Option (Grid 12) := box18909_8_gram4_leftRows.map Grid.ofRows
private theorem box18909_8_gram4_left_eq : splitChild? row18909Orientation.signs box18909_8_gram4_run0 0 0 5 9 (-5235317158711) false = box18909_8_gram4_left := by decide +kernel

private def box18909_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram4_run0 0 0 5 9 (-5235317158711) true).map Grid.toRows)
private def box18909_8_gram4_right : Option (Grid 12) := box18909_8_gram4_rightRows.map Grid.ofRows
private theorem box18909_8_gram4_right_eq : splitChild? row18909Orientation.signs box18909_8_gram4_run0 0 0 5 9 (-5235317158711) true = box18909_8_gram4_right := by decide +kernel

private def box18909_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram4_left.bind (run row18909Orientation.signs 10 0x3062635260526532639065939053539193519051))).map Grid.toRows)
private def box18909_8_gram5_run0 : Option (Grid 12) := box18909_8_gram5_run0Rows.map Grid.ofRows
private theorem box18909_8_gram5_run0_eq : (box18909_8_gram4_left.bind (run row18909Orientation.signs 10 0x3062635260526532639065939053539193519051)) = box18909_8_gram5_run0 := by decide +kernel

private theorem box18909_8_gram5_run : box18909_8_gram4_left.bind (run row18909Orientation.signs 10 0x3062635260526532639065939053539193519051) = box18909_8_gram5_run0 :=
  box18909_8_gram5_run0_eq

def box18909_8_gram5 : Tree 12 := .close 10 0x3062635260526532639065939053539193519051
private theorem box18909_8_gram5_checked : box18909_8_gram5.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram5_run (by decide +kernel)

private def box18909_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram4_right.bind (run row18909Orientation.signs 32 0x40b8b49898b686959865b0658594608498548653b06265326032405185416031321054962196649563956195b265619481939263985364539253b562653221303210b29663959253215361526532549153916390213032104395915321539051))).map Grid.toRows)
private def box18909_8_gram6_run0 : Option (Grid 12) := box18909_8_gram6_run0Rows.map Grid.ofRows
private theorem box18909_8_gram6_run0_eq : (box18909_8_gram4_right.bind (run row18909Orientation.signs 32 0x40b8b49898b686959865b0658594608498548653b06265326032405185416031321054962196649563956195b265619481939263985364539253b562653221303210b29663959253215361526532549153916390213032104395915321539051)) = box18909_8_gram6_run0 := by decide +kernel

private def box18909_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram6_run0.bind (run row18909Orientation.signs 16 0x40b8b49898b686959865b0658594608498548653b06265326032405185416031))).map Grid.toRows)
private def box18909_8_gram6_run32 : Option (Grid 12) := box18909_8_gram6_run32Rows.map Grid.ofRows
private theorem box18909_8_gram6_run32_eq : (box18909_8_gram6_run0.bind (run row18909Orientation.signs 16 0x40b8b49898b686959865b0658594608498548653b06265326032405185416031)) = box18909_8_gram6_run32 := by decide +kernel

private theorem box18909_8_gram6_run : box18909_8_gram4_right.bind (run row18909Orientation.signs 48 0x40b8b49898b686959865b0658594608498548653b06265326032405185416031321054962196649563956195b265619481939263985364539253b562653221303210b29663959253215361526532549153916390213032104395915321539051) = box18909_8_gram6_run32 :=
  run_from_eq row18909Orientation.signs 32 16 0x40b8b49898b686959865b0658594608498548653b06265326032405185416031321054962196649563956195b265619481939263985364539253b562653221303210b29663959253215361526532549153916390213032104395915321539051 box18909_8_gram6_run0_eq (box18909_8_gram6_run32_eq)

def box18909_8_gram6 : Tree 12 := .close 48 0x40b8b49898b686959865b0658594608498548653b06265326032405185416031321054962196649563956195b265619481939263985364539253b562653221303210b29663959253215361526532549153916390213032104395915321539051
private theorem box18909_8_gram6_checked : box18909_8_gram6.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram6_run (by decide +kernel)

def box18909_8_gram4 : Tree 12 := .split 3 0x503153919351 5 9 (-5235317158711) box18909_8_gram5 box18909_8_gram6
private theorem box18909_8_gram4_checked : box18909_8_gram4.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram4_run box18909_8_gram4_left_eq box18909_8_gram4_right_eq box18909_8_gram5_checked box18909_8_gram6_checked

private theorem box18909_8_gram7_run : box18909_8_gram3_right.bind (run row18909Orientation.signs 0 0x0) = box18909_8_gram3_right :=
  run_from_zero row18909Orientation.signs 0 box18909_8_gram3_right

private def box18909_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram3_right 0 0 3 9 (-138133819243530) false).map Grid.toRows)
private def box18909_8_gram7_left : Option (Grid 12) := box18909_8_gram7_leftRows.map Grid.ofRows
private theorem box18909_8_gram7_left_eq : splitChild? row18909Orientation.signs box18909_8_gram3_right 0 0 3 9 (-138133819243530) false = box18909_8_gram7_left := by decide +kernel

private def box18909_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram3_right 0 0 3 9 (-138133819243530) true).map Grid.toRows)
private def box18909_8_gram7_right : Option (Grid 12) := box18909_8_gram7_rightRows.map Grid.ofRows
private theorem box18909_8_gram7_right_eq : splitChild? row18909Orientation.signs box18909_8_gram3_right 0 0 3 9 (-138133819243530) true = box18909_8_gram7_right := by decide +kernel

private def box18909_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram7_left.bind (run row18909Orientation.signs 7 0x6397215381435391439193519531))).map Grid.toRows)
private def box18909_8_gram8_run0 : Option (Grid 12) := box18909_8_gram8_run0Rows.map Grid.ofRows
private theorem box18909_8_gram8_run0_eq : (box18909_8_gram7_left.bind (run row18909Orientation.signs 7 0x6397215381435391439193519531)) = box18909_8_gram8_run0 := by decide +kernel

private theorem box18909_8_gram8_run : box18909_8_gram7_left.bind (run row18909Orientation.signs 7 0x6397215381435391439193519531) = box18909_8_gram8_run0 :=
  box18909_8_gram8_run0_eq

private def box18909_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram8_run0 0 0 1 9 (44652058383977) false).map Grid.toRows)
private def box18909_8_gram8_left : Option (Grid 12) := box18909_8_gram8_leftRows.map Grid.ofRows
private theorem box18909_8_gram8_left_eq : splitChild? row18909Orientation.signs box18909_8_gram8_run0 0 0 1 9 (44652058383977) false = box18909_8_gram8_left := by decide +kernel

private def box18909_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram8_run0 0 0 1 9 (44652058383977) true).map Grid.toRows)
private def box18909_8_gram8_right : Option (Grid 12) := box18909_8_gram8_rightRows.map Grid.ofRows
private theorem box18909_8_gram8_right_eq : splitChild? row18909Orientation.signs box18909_8_gram8_run0 0 0 1 9 (44652058383977) true = box18909_8_gram8_right := by decide +kernel

private def box18909_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram8_left.bind (run row18909Orientation.signs 32 0x5082859182315031852082b68695985365328591b291b9613210b198b986869563956195b18498539253215381436152653285915391935150316390438021303210b498619440839853215381438043603285915391439190519831903121303210))).map Grid.toRows)
private def box18909_8_gram9_run0 : Option (Grid 12) := box18909_8_gram9_run0Rows.map Grid.ofRows
private theorem box18909_8_gram9_run0_eq : (box18909_8_gram8_left.bind (run row18909Orientation.signs 32 0x5082859182315031852082b68695985365328591b291b9613210b198b986869563956195b18498539253215381436152653285915391935150316390438021303210b498619440839853215381438043603285915391439190519831903121303210)) = box18909_8_gram9_run0 := by decide +kernel

private def box18909_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram9_run0.bind (run row18909Orientation.signs 17 0x5082859182315031852082b68695985365328591b291b9613210b198b98686956395))).map Grid.toRows)
private def box18909_8_gram9_run32 : Option (Grid 12) := box18909_8_gram9_run32Rows.map Grid.ofRows
private theorem box18909_8_gram9_run32_eq : (box18909_8_gram9_run0.bind (run row18909Orientation.signs 17 0x5082859182315031852082b68695985365328591b291b9613210b198b98686956395)) = box18909_8_gram9_run32 := by decide +kernel

private theorem box18909_8_gram9_run : box18909_8_gram8_left.bind (run row18909Orientation.signs 49 0x5082859182315031852082b68695985365328591b291b9613210b198b986869563956195b18498539253215381436152653285915391935150316390438021303210b498619440839853215381438043603285915391439190519831903121303210) = box18909_8_gram9_run32 :=
  run_from_eq row18909Orientation.signs 32 17 0x5082859182315031852082b68695985365328591b291b9613210b198b986869563956195b18498539253215381436152653285915391935150316390438021303210b498619440839853215381438043603285915391439190519831903121303210 box18909_8_gram9_run0_eq (box18909_8_gram9_run32_eq)

def box18909_8_gram9 : Tree 12 := .close 49 0x5082859182315031852082b68695985365328591b291b9613210b198b986869563956195b18498539253215381436152653285915391935150316390438021303210b498619440839853215381438043603285915391439190519831903121303210
private theorem box18909_8_gram9_checked : box18909_8_gram9.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram9_run (by decide +kernel)

private def box18909_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram8_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_8_gram10_run0 : Option (Grid 12) := box18909_8_gram10_run0Rows.map Grid.ofRows
private theorem box18909_8_gram10_run0_eq : (box18909_8_gram8_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_8_gram10_run0 := by decide +kernel

private theorem box18909_8_gram10_run : box18909_8_gram8_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_8_gram10_run0 :=
  box18909_8_gram10_run0_eq

def box18909_8_gram10 : Tree 12 := .close 1 0x9531
private theorem box18909_8_gram10_checked : box18909_8_gram10.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram10_run (by decide +kernel)

def box18909_8_gram8 : Tree 12 := .split 7 0x6397215381435391439193519531 1 9 (44652058383977) box18909_8_gram9 box18909_8_gram10
private theorem box18909_8_gram8_checked : box18909_8_gram8.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram7_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram8_run box18909_8_gram8_left_eq box18909_8_gram8_right_eq box18909_8_gram9_checked box18909_8_gram10_checked

private theorem box18909_8_gram11_run : box18909_8_gram7_right.bind (run row18909Orientation.signs 0 0x0) = box18909_8_gram7_right :=
  run_from_zero row18909Orientation.signs 0 box18909_8_gram7_right

private def box18909_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram7_right 0 0 1 9 (44652058383977) false).map Grid.toRows)
private def box18909_8_gram11_left : Option (Grid 12) := box18909_8_gram11_leftRows.map Grid.ofRows
private theorem box18909_8_gram11_left_eq : splitChild? row18909Orientation.signs box18909_8_gram7_right 0 0 1 9 (44652058383977) false = box18909_8_gram11_left := by decide +kernel

private def box18909_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram7_right 0 0 1 9 (44652058383977) true).map Grid.toRows)
private def box18909_8_gram11_right : Option (Grid 12) := box18909_8_gram11_rightRows.map Grid.ofRows
private theorem box18909_8_gram11_right_eq : splitChild? row18909Orientation.signs box18909_8_gram7_right 0 0 1 9 (44652058383977) true = box18909_8_gram11_right := by decide +kernel

private def box18909_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram11_left.bind (run row18909Orientation.signs 14 0x86536532639561526532859185416390619481435491439190519831))).map Grid.toRows)
private def box18909_8_gram12_run0 : Option (Grid 12) := box18909_8_gram12_run0Rows.map Grid.ofRows
private theorem box18909_8_gram12_run0_eq : (box18909_8_gram11_left.bind (run row18909Orientation.signs 14 0x86536532639561526532859185416390619481435491439190519831)) = box18909_8_gram12_run0 := by decide +kernel

private theorem box18909_8_gram12_run : box18909_8_gram11_left.bind (run row18909Orientation.signs 14 0x86536532639561526532859185416390619481435491439190519831) = box18909_8_gram12_run0 :=
  box18909_8_gram12_run0_eq

private def box18909_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram12_run0 0 0 5 9 (39010992203459) false).map Grid.toRows)
private def box18909_8_gram12_left : Option (Grid 12) := box18909_8_gram12_leftRows.map Grid.ofRows
private theorem box18909_8_gram12_left_eq : splitChild? row18909Orientation.signs box18909_8_gram12_run0 0 0 5 9 (39010992203459) false = box18909_8_gram12_left := by decide +kernel

private def box18909_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram12_run0 0 0 5 9 (39010992203459) true).map Grid.toRows)
private def box18909_8_gram12_right : Option (Grid 12) := box18909_8_gram12_rightRows.map Grid.ofRows
private theorem box18909_8_gram12_right_eq : splitChild? row18909Orientation.signs box18909_8_gram12_run0 0 0 5 9 (39010992203459) true = box18909_8_gram12_right := by decide +kernel

private def box18909_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram12_left.bind (run row18909Orientation.signs 32 0x21baa2b8b298b198a8b698b682b6b296a8958695a1959865b98492538253b9a1a6918591b291a971a271b480213085203210a6b8b19882b62196b986b4869276a8958695a1959865b265b065859481947263b16371639253b362b0626532603276918591a9713210b598b195a19561959865b2658594608481647163653276918591a9714051824021303210b5985496b296729642962196b9869276869564956395a195619598658594819472639253653276918591a9712130321054962196a195986592536532a97140518541503121303210549621968695a1956195a975759364539253759154915391))).map Grid.toRows)
private def box18909_8_gram13_run0 : Option (Grid 12) := box18909_8_gram13_run0Rows.map Grid.ofRows
private theorem box18909_8_gram13_run0_eq : (box18909_8_gram12_left.bind (run row18909Orientation.signs 32 0x21baa2b8b298b198a8b698b682b6b296a8958695a1959865b98492538253b9a1a6918591b291a971a271b480213085203210a6b8b19882b62196b986b4869276a8958695a1959865b265b065859481947263b16371639253b362b0626532603276918591a9713210b598b195a19561959865b2658594608481647163653276918591a9714051824021303210b5985496b296729642962196b9869276869564956395a195619598658594819472639253653276918591a9712130321054962196a195986592536532a97140518541503121303210549621968695a1956195a975759364539253759154915391)) = box18909_8_gram13_run0 := by decide +kernel

private def box18909_8_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram13_run0.bind (run row18909Orientation.signs 32 0x21baa2b8b298b198a8b698b682b6b296a8958695a1959865b98492538253b9a1a6918591b291a971a271b480213085203210a6b8b19882b62196b986b4869276a8958695a1959865b265b065859481947263b16371639253b362b0626532603276918591a9713210b598b195a19561959865b2658594608481647163653276918591a9714051824021303210b5985496b296729642962196b9869276869564956395a1956195986585948194))).map Grid.toRows)
private def box18909_8_gram13_run32 : Option (Grid 12) := box18909_8_gram13_run32Rows.map Grid.ofRows
private theorem box18909_8_gram13_run32_eq : (box18909_8_gram13_run0.bind (run row18909Orientation.signs 32 0x21baa2b8b298b198a8b698b682b6b296a8958695a1959865b98492538253b9a1a6918591b291a971a271b480213085203210a6b8b19882b62196b986b4869276a8958695a1959865b265b065859481947263b16371639253b362b0626532603276918591a9713210b598b195a19561959865b2658594608481647163653276918591a9714051824021303210b5985496b296729642962196b9869276869564956395a1956195986585948194)) = box18909_8_gram13_run32 := by decide +kernel

private def box18909_8_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram13_run32.bind (run row18909Orientation.signs 32 0x21baa2b8b298b198a8b698b682b6b296a8958695a1959865b98492538253b9a1a6918591b291a971a271b480213085203210a6b8b19882b62196b986b4869276a8958695a1959865b265b065859481947263b16371639253b362b0626532603276918591a9713210b598b195))).map Grid.toRows)
private def box18909_8_gram13_run64 : Option (Grid 12) := box18909_8_gram13_run64Rows.map Grid.ofRows
private theorem box18909_8_gram13_run64_eq : (box18909_8_gram13_run32.bind (run row18909Orientation.signs 32 0x21baa2b8b298b198a8b698b682b6b296a8958695a1959865b98492538253b9a1a6918591b291a971a271b480213085203210a6b8b19882b62196b986b4869276a8958695a1959865b265b065859481947263b16371639253b362b0626532603276918591a9713210b598b195)) = box18909_8_gram13_run64 := by decide +kernel

private def box18909_8_gram13_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram13_run64.bind (run row18909Orientation.signs 22 0x21baa2b8b298b198a8b698b682b6b296a8958695a1959865b98492538253b9a1a6918591b291a971a271b480))).map Grid.toRows)
private def box18909_8_gram13_run96 : Option (Grid 12) := box18909_8_gram13_run96Rows.map Grid.ofRows
private theorem box18909_8_gram13_run96_eq : (box18909_8_gram13_run64.bind (run row18909Orientation.signs 22 0x21baa2b8b298b198a8b698b682b6b296a8958695a1959865b98492538253b9a1a6918591b291a971a271b480)) = box18909_8_gram13_run96 := by decide +kernel

private theorem box18909_8_gram13_run : box18909_8_gram12_left.bind (run row18909Orientation.signs 118 0x21baa2b8b298b198a8b698b682b6b296a8958695a1959865b98492538253b9a1a6918591b291a971a271b480213085203210a6b8b19882b62196b986b4869276a8958695a1959865b265b065859481947263b16371639253b362b0626532603276918591a9713210b598b195a19561959865b2658594608481647163653276918591a9714051824021303210b5985496b296729642962196b9869276869564956395a195619598658594819472639253653276918591a9712130321054962196a195986592536532a97140518541503121303210549621968695a1956195a975759364539253759154915391) = box18909_8_gram13_run96 :=
  run_from_eq row18909Orientation.signs 32 86 0x21baa2b8b298b198a8b698b682b6b296a8958695a1959865b98492538253b9a1a6918591b291a971a271b480213085203210a6b8b19882b62196b986b4869276a8958695a1959865b265b065859481947263b16371639253b362b0626532603276918591a9713210b598b195a19561959865b2658594608481647163653276918591a9714051824021303210b5985496b296729642962196b9869276869564956395a195619598658594819472639253653276918591a9712130321054962196a195986592536532a97140518541503121303210549621968695a1956195a975759364539253759154915391 box18909_8_gram13_run0_eq (run_from_eq row18909Orientation.signs 32 54 0x21baa2b8b298b198a8b698b682b6b296a8958695a1959865b98492538253b9a1a6918591b291a971a271b480213085203210a6b8b19882b62196b986b4869276a8958695a1959865b265b065859481947263b16371639253b362b0626532603276918591a9713210b598b195a19561959865b2658594608481647163653276918591a9714051824021303210b5985496b296729642962196b9869276869564956395a1956195986585948194 box18909_8_gram13_run32_eq (run_from_eq row18909Orientation.signs 32 22 0x21baa2b8b298b198a8b698b682b6b296a8958695a1959865b98492538253b9a1a6918591b291a971a271b480213085203210a6b8b19882b62196b986b4869276a8958695a1959865b265b065859481947263b16371639253b362b0626532603276918591a9713210b598b195 box18909_8_gram13_run64_eq (box18909_8_gram13_run96_eq)))

def box18909_8_gram13 : Tree 12 := .close 118 0x21baa2b8b298b198a8b698b682b6b296a8958695a1959865b98492538253b9a1a6918591b291a971a271b480213085203210a6b8b19882b62196b986b4869276a8958695a1959865b265b065859481947263b16371639253b362b0626532603276918591a9713210b598b195a19561959865b2658594608481647163653276918591a9714051824021303210b5985496b296729642962196b9869276869564956395a195619598658594819472639253653276918591a9712130321054962196a195986592536532a97140518541503121303210549621968695a1956195a975759364539253759154915391
private theorem box18909_8_gram13_checked : box18909_8_gram13.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram13_run (by decide +kernel)

private def box18909_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram12_right.bind (run row18909Orientation.signs 15 0xa195a971a195a971a195a9718541a195a971a195a9716195a17575915491))).map Grid.toRows)
private def box18909_8_gram14_run0 : Option (Grid 12) := box18909_8_gram14_run0Rows.map Grid.ofRows
private theorem box18909_8_gram14_run0_eq : (box18909_8_gram12_right.bind (run row18909Orientation.signs 15 0xa195a971a195a971a195a9718541a195a971a195a9716195a17575915491)) = box18909_8_gram14_run0 := by decide +kernel

private theorem box18909_8_gram14_run : box18909_8_gram12_right.bind (run row18909Orientation.signs 15 0xa195a971a195a971a195a9718541a195a971a195a9716195a17575915491) = box18909_8_gram14_run0 :=
  box18909_8_gram14_run0_eq

private def box18909_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram14_run0 0 0 3 9 (-118816688435957) false).map Grid.toRows)
private def box18909_8_gram14_left : Option (Grid 12) := box18909_8_gram14_leftRows.map Grid.ofRows
private theorem box18909_8_gram14_left_eq : splitChild? row18909Orientation.signs box18909_8_gram14_run0 0 0 3 9 (-118816688435957) false = box18909_8_gram14_left := by decide +kernel

private def box18909_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram14_run0 0 0 3 9 (-118816688435957) true).map Grid.toRows)
private def box18909_8_gram14_right : Option (Grid 12) := box18909_8_gram14_rightRows.map Grid.ofRows
private theorem box18909_8_gram14_right_eq : splitChild? row18909Orientation.signs box18909_8_gram14_run0 0 0 3 9 (-118816688435957) true = box18909_8_gram14_right := by decide +kernel

private def box18909_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram14_left.bind (run row18909Orientation.signs 28 0xa198a8b68695a19598656532a6918591a971321086baa6b86397a8b68695719398532153854381436532a891a691859153914391a9719831))).map Grid.toRows)
private def box18909_8_gram15_run0 : Option (Grid 12) := box18909_8_gram15_run0Rows.map Grid.ofRows
private theorem box18909_8_gram15_run0_eq : (box18909_8_gram14_left.bind (run row18909Orientation.signs 28 0xa198a8b68695a19598656532a6918591a971321086baa6b86397a8b68695719398532153854381436532a891a691859153914391a9719831)) = box18909_8_gram15_run0 := by decide +kernel

private theorem box18909_8_gram15_run : box18909_8_gram14_left.bind (run row18909Orientation.signs 28 0xa198a8b68695a19598656532a6918591a971321086baa6b86397a8b68695719398532153854381436532a891a691859153914391a9719831) = box18909_8_gram15_run0 :=
  box18909_8_gram15_run0_eq

def box18909_8_gram15 : Tree 12 := .close 28 0xa198a8b68695a19598656532a6918591a971321086baa6b86397a8b68695719398532153854381436532a891a691859153914391a9719831
private theorem box18909_8_gram15_checked : box18909_8_gram15.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram15_run (by decide +kernel)

private def box18909_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram14_right.bind (run row18909Orientation.signs 25 0xa198a8b6869598656532321086ba85a9a8b6219692a5a891a691a971a25186baa8b68695a195a891a691a971a67171939853))).map Grid.toRows)
private def box18909_8_gram16_run0 : Option (Grid 12) := box18909_8_gram16_run0Rows.map Grid.ofRows
private theorem box18909_8_gram16_run0_eq : (box18909_8_gram14_right.bind (run row18909Orientation.signs 25 0xa198a8b6869598656532321086ba85a9a8b6219692a5a891a691a971a25186baa8b68695a195a891a691a971a67171939853)) = box18909_8_gram16_run0 := by decide +kernel

private theorem box18909_8_gram16_run : box18909_8_gram14_right.bind (run row18909Orientation.signs 25 0xa198a8b6869598656532321086ba85a9a8b6219692a5a891a691a971a25186baa8b68695a195a891a691a971a67171939853) = box18909_8_gram16_run0 :=
  box18909_8_gram16_run0_eq

def box18909_8_gram16 : Tree 12 := .close 25 0xa198a8b6869598656532321086ba85a9a8b6219692a5a891a691a971a25186baa8b68695a195a891a691a971a67171939853
private theorem box18909_8_gram16_checked : box18909_8_gram16.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram16_run (by decide +kernel)

def box18909_8_gram14 : Tree 12 := .split 15 0xa195a971a195a971a195a9718541a195a971a195a9716195a17575915491 3 9 (-118816688435957) box18909_8_gram15 box18909_8_gram16
private theorem box18909_8_gram14_checked : box18909_8_gram14.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram14_run box18909_8_gram14_left_eq box18909_8_gram14_right_eq box18909_8_gram15_checked box18909_8_gram16_checked

def box18909_8_gram12 : Tree 12 := .split 14 0x86536532639561526532859185416390619481435491439190519831 5 9 (39010992203459) box18909_8_gram13 box18909_8_gram14
private theorem box18909_8_gram12_checked : box18909_8_gram12.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram12_run box18909_8_gram12_left_eq box18909_8_gram12_right_eq box18909_8_gram13_checked box18909_8_gram14_checked

private def box18909_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram11_right.bind (run row18909Orientation.signs 18 0x926192519231213032102196619561946453925361526532435154316390549143919051))).map Grid.toRows)
private def box18909_8_gram17_run0 : Option (Grid 12) := box18909_8_gram17_run0Rows.map Grid.ofRows
private theorem box18909_8_gram17_run0_eq : (box18909_8_gram11_right.bind (run row18909Orientation.signs 18 0x926192519231213032102196619561946453925361526532435154316390549143919051)) = box18909_8_gram17_run0 := by decide +kernel

private theorem box18909_8_gram17_run : box18909_8_gram11_right.bind (run row18909Orientation.signs 18 0x926192519231213032102196619561946453925361526532435154316390549143919051) = box18909_8_gram17_run0 :=
  box18909_8_gram17_run0_eq

def box18909_8_gram17 : Tree 12 := .close 18 0x926192519231213032102196619561946453925361526532435154316390549143919051
private theorem box18909_8_gram17_checked : box18909_8_gram17.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram17_run (by decide +kernel)

def box18909_8_gram11 : Tree 12 := .split 0 0x0 1 9 (44652058383977) box18909_8_gram12 box18909_8_gram17
private theorem box18909_8_gram11_checked : box18909_8_gram11.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram11_run box18909_8_gram11_left_eq box18909_8_gram11_right_eq box18909_8_gram12_checked box18909_8_gram17_checked

def box18909_8_gram7 : Tree 12 := .split 0 0x0 3 9 (-138133819243530) box18909_8_gram8 box18909_8_gram11
private theorem box18909_8_gram7_checked : box18909_8_gram7.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram7_run box18909_8_gram7_left_eq box18909_8_gram7_right_eq box18909_8_gram8_checked box18909_8_gram11_checked

def box18909_8_gram3 : Tree 12 := .split 0 0x0 5 9 (16887837522374) box18909_8_gram4 box18909_8_gram7
private theorem box18909_8_gram3_checked : box18909_8_gram3.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram3_run box18909_8_gram3_left_eq box18909_8_gram3_right_eq box18909_8_gram4_checked box18909_8_gram7_checked

private def box18909_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram2_right.bind (run row18909Orientation.signs 17 0x63546453639265325491539143916390321092539153215390535391935190519531))).map Grid.toRows)
private def box18909_8_gram18_run0 : Option (Grid 12) := box18909_8_gram18_run0Rows.map Grid.ofRows
private theorem box18909_8_gram18_run0_eq : (box18909_8_gram2_right.bind (run row18909Orientation.signs 17 0x63546453639265325491539143916390321092539153215390535391935190519531)) = box18909_8_gram18_run0 := by decide +kernel

private theorem box18909_8_gram18_run : box18909_8_gram2_right.bind (run row18909Orientation.signs 17 0x63546453639265325491539143916390321092539153215390535391935190519531) = box18909_8_gram18_run0 :=
  box18909_8_gram18_run0_eq

def box18909_8_gram18 : Tree 12 := .close 17 0x63546453639265325491539143916390321092539153215390535391935190519531
private theorem box18909_8_gram18_checked : box18909_8_gram18.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram18_run (by decide +kernel)

def box18909_8_gram2 : Tree 12 := .split 3 0x639791539531 1 9 (67073082369862) box18909_8_gram3 box18909_8_gram18
theorem box18909_8_gram2_checked : box18909_8_gram2.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram2_run box18909_8_gram2_left_eq box18909_8_gram2_right_eq box18909_8_gram3_checked box18909_8_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
