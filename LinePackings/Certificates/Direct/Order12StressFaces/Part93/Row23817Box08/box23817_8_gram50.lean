module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box08.Bounds

/-! # Gram checks for row 23817 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23817_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram38_right.bind (run row23817Orientation.signs 13 0x4251213032105461426121303210b16261522130321021303210))).map Grid.toRows)
private def box23817_8_gram50_run0 : Option (Grid 12) := box23817_8_gram50_run0Rows.map Grid.ofRows
private theorem box23817_8_gram50_run0_eq : (box23817_8_gram38_right.bind (run row23817Orientation.signs 13 0x4251213032105461426121303210b16261522130321021303210)) = box23817_8_gram50_run0 := by decide +kernel

private theorem box23817_8_gram50_run : box23817_8_gram38_right.bind (run row23817Orientation.signs 13 0x4251213032105461426121303210b16261522130321021303210) = box23817_8_gram50_run0 :=
  box23817_8_gram50_run0_eq

private def box23817_8_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram50_run0 0 0 0 7 (188629634969160) false).map Grid.toRows)
private def box23817_8_gram50_left : Option (Grid 12) := box23817_8_gram50_leftRows.map Grid.ofRows
private theorem box23817_8_gram50_left_eq : splitChild? row23817Orientation.signs box23817_8_gram50_run0 0 0 0 7 (188629634969160) false = box23817_8_gram50_left := by decide +kernel

private def box23817_8_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram50_run0 0 0 0 7 (188629634969160) true).map Grid.toRows)
private def box23817_8_gram50_right : Option (Grid 12) := box23817_8_gram50_rightRows.map Grid.ofRows
private theorem box23817_8_gram50_right_eq : splitChild? row23817Orientation.signs box23817_8_gram50_run0 0 0 0 7 (188629634969160) true = box23817_8_gram50_right := by decide +kernel

private def box23817_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram50_left.bind (run row23817Orientation.signs 1 0x7320))).map Grid.toRows)
private def box23817_8_gram51_run0 : Option (Grid 12) := box23817_8_gram51_run0Rows.map Grid.ofRows
private theorem box23817_8_gram51_run0_eq : (box23817_8_gram50_left.bind (run row23817Orientation.signs 1 0x7320)) = box23817_8_gram51_run0 := by decide +kernel

private theorem box23817_8_gram51_run : box23817_8_gram50_left.bind (run row23817Orientation.signs 1 0x7320) = box23817_8_gram51_run0 :=
  box23817_8_gram51_run0_eq

private def box23817_8_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram51_run0 0 0 1 2 (93254990809796) false).map Grid.toRows)
private def box23817_8_gram51_left : Option (Grid 12) := box23817_8_gram51_leftRows.map Grid.ofRows
private theorem box23817_8_gram51_left_eq : splitChild? row23817Orientation.signs box23817_8_gram51_run0 0 0 1 2 (93254990809796) false = box23817_8_gram51_left := by decide +kernel

private def box23817_8_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram51_run0 0 0 1 2 (93254990809796) true).map Grid.toRows)
private def box23817_8_gram51_right : Option (Grid 12) := box23817_8_gram51_rightRows.map Grid.ofRows
private theorem box23817_8_gram51_right_eq : splitChild? row23817Orientation.signs box23817_8_gram51_run0 0 0 1 2 (93254990809796) true = box23817_8_gram51_right := by decide +kernel

private def box23817_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram51_left.bind (run row23817Orientation.signs 32 0x8061a641a176a072a243b382a37281328271a6414321a1764261a641762164b091609163b362b162b062635261526052b34242514051542173215321502171203210))).map Grid.toRows)
private def box23817_8_gram52_run0 : Option (Grid 12) := box23817_8_gram52_run0Rows.map Grid.ofRows
private theorem box23817_8_gram52_run0_eq : (box23817_8_gram51_left.bind (run row23817Orientation.signs 32 0x8061a641a176a072a243b382a37281328271a6414321a1764261a641762164b091609163b362b162b062635261526052b34242514051542173215321502171203210)) = box23817_8_gram52_run0 := by decide +kernel

private def box23817_8_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram52_run0.bind (run row23817Orientation.signs 1 0x8061))).map Grid.toRows)
private def box23817_8_gram52_run32 : Option (Grid 12) := box23817_8_gram52_run32Rows.map Grid.ofRows
private theorem box23817_8_gram52_run32_eq : (box23817_8_gram52_run0.bind (run row23817Orientation.signs 1 0x8061)) = box23817_8_gram52_run32 := by decide +kernel

private theorem box23817_8_gram52_run : box23817_8_gram51_left.bind (run row23817Orientation.signs 33 0x8061a641a176a072a243b382a37281328271a6414321a1764261a641762164b091609163b362b162b062635261526052b34242514051542173215321502171203210) = box23817_8_gram52_run32 :=
  run_from_eq row23817Orientation.signs 32 1 0x8061a641a176a072a243b382a37281328271a6414321a1764261a641762164b091609163b362b162b062635261526052b34242514051542173215321502171203210 box23817_8_gram52_run0_eq (box23817_8_gram52_run32_eq)

private def box23817_8_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram52_run32 0 0 0 7 (179388049303286) false).map Grid.toRows)
private def box23817_8_gram52_left : Option (Grid 12) := box23817_8_gram52_leftRows.map Grid.ofRows
private theorem box23817_8_gram52_left_eq : splitChild? row23817Orientation.signs box23817_8_gram52_run32 0 0 0 7 (179388049303286) false = box23817_8_gram52_left := by decide +kernel

private def box23817_8_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram52_run32 0 0 0 7 (179388049303286) true).map Grid.toRows)
private def box23817_8_gram52_right : Option (Grid 12) := box23817_8_gram52_rightRows.map Grid.ofRows
private theorem box23817_8_gram52_right_eq : splitChild? row23817Orientation.signs box23817_8_gram52_run32 0 0 0 7 (179388049303286) true = box23817_8_gram52_right := by decide +kernel

private def box23817_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram52_left.bind (run row23817Orientation.signs 32 0xb0a9a096a076b094b083b963904343b2b382b3424361b26142614061b9a094a064a0a690ba40a640a076b06164b0a690a076b132b061a690a076b382b132827176217120))).map Grid.toRows)
private def box23817_8_gram53_run0 : Option (Grid 12) := box23817_8_gram53_run0Rows.map Grid.ofRows
private theorem box23817_8_gram53_run0_eq : (box23817_8_gram52_left.bind (run row23817Orientation.signs 32 0xb0a9a096a076b094b083b963904343b2b382b3424361b26142614061b9a094a064a0a690ba40a640a076b06164b0a690a076b132b061a690a076b382b132827176217120)) = box23817_8_gram53_run0 := by decide +kernel

private def box23817_8_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram53_run0.bind (run row23817Orientation.signs 2 0xb0a9a096))).map Grid.toRows)
private def box23817_8_gram53_run32 : Option (Grid 12) := box23817_8_gram53_run32Rows.map Grid.ofRows
private theorem box23817_8_gram53_run32_eq : (box23817_8_gram53_run0.bind (run row23817Orientation.signs 2 0xb0a9a096)) = box23817_8_gram53_run32 := by decide +kernel

private theorem box23817_8_gram53_run : box23817_8_gram52_left.bind (run row23817Orientation.signs 34 0xb0a9a096a076b094b083b963904343b2b382b3424361b26142614061b9a094a064a0a690ba40a640a076b06164b0a690a076b132b061a690a076b382b132827176217120) = box23817_8_gram53_run32 :=
  run_from_eq row23817Orientation.signs 32 2 0xb0a9a096a076b094b083b963904343b2b382b3424361b26142614061b9a094a064a0a690ba40a640a076b06164b0a690a076b132b061a690a076b382b132827176217120 box23817_8_gram53_run0_eq (box23817_8_gram53_run32_eq)

def box23817_8_gram53 : Tree 12 := .close 34 0xb0a9a096a076b094b083b963904343b2b382b3424361b26142614061b9a094a064a0a690ba40a640a076b06164b0a690a076b132b061a690a076b382b132827176217120
private theorem box23817_8_gram53_checked : box23817_8_gram53.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram52_left = true :=
  Tree.checkToFrom_close_eq box23817_8_gram53_run (by decide +kernel)

private def box23817_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram52_right.bind (run row23817Orientation.signs 32 0x91a7a1769176a1b497a4975391627532b1327461b26194b064b094a0ba90a69073b894a7a07692b390b3b9639753b382b732b13282717461b261b0614061b32164b0a69073b8a07690b3b963b382b732b13281328271b261b0614061a6417621b32164b0b9607160a176b193b083b963b263b3829162813282719231762173207120))).map Grid.toRows)
private def box23817_8_gram54_run0 : Option (Grid 12) := box23817_8_gram54_run0Rows.map Grid.ofRows
private theorem box23817_8_gram54_run0_eq : (box23817_8_gram52_right.bind (run row23817Orientation.signs 32 0x91a7a1769176a1b497a4975391627532b1327461b26194b064b094a0ba90a69073b894a7a07692b390b3b9639753b382b732b13282717461b261b0614061b32164b0a69073b8a07690b3b963b382b732b13281328271b261b0614061a6417621b32164b0b9607160a176b193b083b963b263b3829162813282719231762173207120)) = box23817_8_gram54_run0 := by decide +kernel

private def box23817_8_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram54_run0.bind (run row23817Orientation.signs 32 0x91a7a1769176a1b497a4975391627532b1327461b26194b064b094a0ba90a69073b894a7a07692b390b3b9639753b382b732b13282717461b261b0614061b32164b0))).map Grid.toRows)
private def box23817_8_gram54_run32 : Option (Grid 12) := box23817_8_gram54_run32Rows.map Grid.ofRows
private theorem box23817_8_gram54_run32_eq : (box23817_8_gram54_run0.bind (run row23817Orientation.signs 32 0x91a7a1769176a1b497a4975391627532b1327461b26194b064b094a0ba90a69073b894a7a07692b390b3b9639753b382b732b13282717461b261b0614061b32164b0)) = box23817_8_gram54_run32 := by decide +kernel

private def box23817_8_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram54_run32.bind (run row23817Orientation.signs 1 0x91a7))).map Grid.toRows)
private def box23817_8_gram54_run64 : Option (Grid 12) := box23817_8_gram54_run64Rows.map Grid.ofRows
private theorem box23817_8_gram54_run64_eq : (box23817_8_gram54_run32.bind (run row23817Orientation.signs 1 0x91a7)) = box23817_8_gram54_run64 := by decide +kernel

private theorem box23817_8_gram54_run : box23817_8_gram52_right.bind (run row23817Orientation.signs 65 0x91a7a1769176a1b497a4975391627532b1327461b26194b064b094a0ba90a69073b894a7a07692b390b3b9639753b382b732b13282717461b261b0614061b32164b0a69073b8a07690b3b963b382b732b13281328271b261b0614061a6417621b32164b0b9607160a176b193b083b963b263b3829162813282719231762173207120) = box23817_8_gram54_run64 :=
  run_from_eq row23817Orientation.signs 32 33 0x91a7a1769176a1b497a4975391627532b1327461b26194b064b094a0ba90a69073b894a7a07692b390b3b9639753b382b732b13282717461b261b0614061b32164b0a69073b8a07690b3b963b382b732b13281328271b261b0614061a6417621b32164b0b9607160a176b193b083b963b263b3829162813282719231762173207120 box23817_8_gram54_run0_eq (run_from_eq row23817Orientation.signs 32 1 0x91a7a1769176a1b497a4975391627532b1327461b26194b064b094a0ba90a69073b894a7a07692b390b3b9639753b382b732b13282717461b261b0614061b32164b0 box23817_8_gram54_run32_eq (box23817_8_gram54_run64_eq))

def box23817_8_gram54 : Tree 12 := .close 65 0x91a7a1769176a1b497a4975391627532b1327461b26194b064b094a0ba90a69073b894a7a07692b390b3b9639753b382b732b13282717461b261b0614061b32164b0a69073b8a07690b3b963b382b732b13281328271b261b0614061a6417621b32164b0b9607160a176b193b083b963b263b3829162813282719231762173207120
private theorem box23817_8_gram54_checked : box23817_8_gram54.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram52_right = true :=
  Tree.checkToFrom_close_eq box23817_8_gram54_run (by decide +kernel)

def box23817_8_gram52 : Tree 12 := .split 33 0x8061a641a176a072a243b382a37281328271a6414321a1764261a641762164b091609163b362b162b062635261526052b34242514051542173215321502171203210 0 7 (179388049303286) box23817_8_gram53 box23817_8_gram54
private theorem box23817_8_gram52_checked : box23817_8_gram52.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram51_left = true :=
  Tree.checkToFrom_split_eq box23817_8_gram52_run box23817_8_gram52_left_eq box23817_8_gram52_right_eq box23817_8_gram53_checked box23817_8_gram54_checked

private def box23817_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram51_right.bind (run row23817Orientation.signs 32 0x40a990a7a07697a4a09497539043746140617621432164b094a064a0a6909460a6402130712074a973b894a7a07697a4b083b382b3626352b73282717461b26142614061903194b064b0a6903210a0b794a7b187a076ba74b083b96391639753b382a072b362b062635261526052b73275328132b7818271b7617461b26140614051a641762173215321502164b09160213071203210b083a243b382b182a372b362b162b062635261526052b3428132803282714261425140515421532143215021213071203210))).map Grid.toRows)
private def box23817_8_gram55_run0 : Option (Grid 12) := box23817_8_gram55_run0Rows.map Grid.ofRows
private theorem box23817_8_gram55_run0_eq : (box23817_8_gram51_right.bind (run row23817Orientation.signs 32 0x40a990a7a07697a4a09497539043746140617621432164b094a064a0a6909460a6402130712074a973b894a7a07697a4b083b382b3626352b73282717461b26142614061903194b064b0a6903210a0b794a7b187a076ba74b083b96391639753b382a072b362b062635261526052b73275328132b7818271b7617461b26140614051a641762173215321502164b09160213071203210b083a243b382b182a372b362b162b062635261526052b3428132803282714261425140515421532143215021213071203210)) = box23817_8_gram55_run0 := by decide +kernel

private def box23817_8_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram55_run0.bind (run row23817Orientation.signs 32 0x40a990a7a07697a4a09497539043746140617621432164b094a064a0a6909460a6402130712074a973b894a7a07697a4b083b382b3626352b73282717461b26142614061903194b064b0a6903210a0b794a7b187a076ba74b083b96391639753b382a072b362b062635261526052b73275328132b7818271b7617461b26140614051a64176217321))).map Grid.toRows)
private def box23817_8_gram55_run32 : Option (Grid 12) := box23817_8_gram55_run32Rows.map Grid.ofRows
private theorem box23817_8_gram55_run32_eq : (box23817_8_gram55_run0.bind (run row23817Orientation.signs 32 0x40a990a7a07697a4a09497539043746140617621432164b094a064a0a6909460a6402130712074a973b894a7a07697a4b083b382b3626352b73282717461b26142614061903194b064b0a6903210a0b794a7b187a076ba74b083b96391639753b382a072b362b062635261526052b73275328132b7818271b7617461b26140614051a64176217321)) = box23817_8_gram55_run32 := by decide +kernel

private def box23817_8_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram55_run32.bind (run row23817Orientation.signs 32 0x40a990a7a07697a4a09497539043746140617621432164b094a064a0a6909460a6402130712074a973b894a7a07697a4b083b382b3626352b73282717461b26142614061903194b0))).map Grid.toRows)
private def box23817_8_gram55_run64 : Option (Grid 12) := box23817_8_gram55_run64Rows.map Grid.ofRows
private theorem box23817_8_gram55_run64_eq : (box23817_8_gram55_run32.bind (run row23817Orientation.signs 32 0x40a990a7a07697a4a09497539043746140617621432164b094a064a0a6909460a6402130712074a973b894a7a07697a4b083b382b3626352b73282717461b26142614061903194b0)) = box23817_8_gram55_run64 := by decide +kernel

private def box23817_8_gram55_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram55_run64.bind (run row23817Orientation.signs 4 0x40a990a7a07697a4))).map Grid.toRows)
private def box23817_8_gram55_run96 : Option (Grid 12) := box23817_8_gram55_run96Rows.map Grid.ofRows
private theorem box23817_8_gram55_run96_eq : (box23817_8_gram55_run64.bind (run row23817Orientation.signs 4 0x40a990a7a07697a4)) = box23817_8_gram55_run96 := by decide +kernel

private theorem box23817_8_gram55_run : box23817_8_gram51_right.bind (run row23817Orientation.signs 100 0x40a990a7a07697a4a09497539043746140617621432164b094a064a0a6909460a6402130712074a973b894a7a07697a4b083b382b3626352b73282717461b26142614061903194b064b0a6903210a0b794a7b187a076ba74b083b96391639753b382a072b362b062635261526052b73275328132b7818271b7617461b26140614051a641762173215321502164b09160213071203210b083a243b382b182a372b362b162b062635261526052b3428132803282714261425140515421532143215021213071203210) = box23817_8_gram55_run96 :=
  run_from_eq row23817Orientation.signs 32 68 0x40a990a7a07697a4a09497539043746140617621432164b094a064a0a6909460a6402130712074a973b894a7a07697a4b083b382b3626352b73282717461b26142614061903194b064b0a6903210a0b794a7b187a076ba74b083b96391639753b382a072b362b062635261526052b73275328132b7818271b7617461b26140614051a641762173215321502164b09160213071203210b083a243b382b182a372b362b162b062635261526052b3428132803282714261425140515421532143215021213071203210 box23817_8_gram55_run0_eq (run_from_eq row23817Orientation.signs 32 36 0x40a990a7a07697a4a09497539043746140617621432164b094a064a0a6909460a6402130712074a973b894a7a07697a4b083b382b3626352b73282717461b26142614061903194b064b0a6903210a0b794a7b187a076ba74b083b96391639753b382a072b362b062635261526052b73275328132b7818271b7617461b26140614051a64176217321 box23817_8_gram55_run32_eq (run_from_eq row23817Orientation.signs 32 4 0x40a990a7a07697a4a09497539043746140617621432164b094a064a0a6909460a6402130712074a973b894a7a07697a4b083b382b3626352b73282717461b26142614061903194b0 box23817_8_gram55_run64_eq (box23817_8_gram55_run96_eq)))

def box23817_8_gram55 : Tree 12 := .close 100 0x40a990a7a07697a4a09497539043746140617621432164b094a064a0a6909460a6402130712074a973b894a7a07697a4b083b382b3626352b73282717461b26142614061903194b064b0a6903210a0b794a7b187a076ba74b083b96391639753b382a072b362b062635261526052b73275328132b7818271b7617461b26140614051a641762173215321502164b09160213071203210b083a243b382b182a372b362b162b062635261526052b3428132803282714261425140515421532143215021213071203210
private theorem box23817_8_gram55_checked : box23817_8_gram55.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram51_right = true :=
  Tree.checkToFrom_close_eq box23817_8_gram55_run (by decide +kernel)

def box23817_8_gram51 : Tree 12 := .split 1 0x7320 1 2 (93254990809796) box23817_8_gram52 box23817_8_gram55
private theorem box23817_8_gram51_checked : box23817_8_gram51.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram50_left = true :=
  Tree.checkToFrom_split_eq box23817_8_gram51_run box23817_8_gram51_left_eq box23817_8_gram51_right_eq box23817_8_gram52_checked box23817_8_gram55_checked

private def box23817_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram50_right.bind (run row23817Orientation.signs 4 0xb382827173207120))).map Grid.toRows)
private def box23817_8_gram56_run0 : Option (Grid 12) := box23817_8_gram56_run0Rows.map Grid.ofRows
private theorem box23817_8_gram56_run0_eq : (box23817_8_gram50_right.bind (run row23817Orientation.signs 4 0xb382827173207120)) = box23817_8_gram56_run0 := by decide +kernel

private theorem box23817_8_gram56_run : box23817_8_gram50_right.bind (run row23817Orientation.signs 4 0xb382827173207120) = box23817_8_gram56_run0 :=
  box23817_8_gram56_run0_eq

private def box23817_8_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram56_run0 0 0 1 2 (93254990809796) false).map Grid.toRows)
private def box23817_8_gram56_left : Option (Grid 12) := box23817_8_gram56_leftRows.map Grid.ofRows
private theorem box23817_8_gram56_left_eq : splitChild? row23817Orientation.signs box23817_8_gram56_run0 0 0 1 2 (93254990809796) false = box23817_8_gram56_left := by decide +kernel

private def box23817_8_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_8_gram56_run0 0 0 1 2 (93254990809796) true).map Grid.toRows)
private def box23817_8_gram56_right : Option (Grid 12) := box23817_8_gram56_rightRows.map Grid.ofRows
private theorem box23817_8_gram56_right_eq : splitChild? row23817Orientation.signs box23817_8_gram56_run0 0 0 1 2 (93254990809796) true = box23817_8_gram56_right := by decide +kernel

private def box23817_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram56_left.bind (run row23817Orientation.signs 32 0xb1a4ba93b193b963916363b2b382a372a172916271328271b261b32173b8a395a584a284a87454b392b382b342b3b193b963b263a54384b243b2b3829162b732b5328532813282718461746142618621b32164b0b9609160716073b885b6a57692b382b390b3b083b963b263b382a372b362b162b062635261526052b732b532b132813280328271405176215421b321732153214321502171203210))).map Grid.toRows)
private def box23817_8_gram57_run0 : Option (Grid 12) := box23817_8_gram57_run0Rows.map Grid.ofRows
private theorem box23817_8_gram57_run0_eq : (box23817_8_gram56_left.bind (run row23817Orientation.signs 32 0xb1a4ba93b193b963916363b2b382a372a172916271328271b261b32173b8a395a584a284a87454b392b382b342b3b193b963b263a54384b243b2b3829162b732b5328532813282718461746142618621b32164b0b9609160716073b885b6a57692b382b390b3b083b963b263b382a372b362b162b062635261526052b732b532b132813280328271405176215421b321732153214321502171203210)) = box23817_8_gram57_run0 := by decide +kernel

private def box23817_8_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram57_run0.bind (run row23817Orientation.signs 32 0xb1a4ba93b193b963916363b2b382a372a172916271328271b261b32173b8a395a584a284a87454b392b382b342b3b193b963b263a54384b243b2b3829162b732b5328532813282718461746142618621b32164b0b9609160716073b8))).map Grid.toRows)
private def box23817_8_gram57_run32 : Option (Grid 12) := box23817_8_gram57_run32Rows.map Grid.ofRows
private theorem box23817_8_gram57_run32_eq : (box23817_8_gram57_run0.bind (run row23817Orientation.signs 32 0xb1a4ba93b193b963916363b2b382a372a172916271328271b261b32173b8a395a584a284a87454b392b382b342b3b193b963b263a54384b243b2b3829162b732b5328532813282718461746142618621b32164b0b9609160716073b8)) = box23817_8_gram57_run32 := by decide +kernel

private def box23817_8_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram57_run32.bind (run row23817Orientation.signs 14 0xb1a4ba93b193b963916363b2b382a372a172916271328271b261b321))).map Grid.toRows)
private def box23817_8_gram57_run64 : Option (Grid 12) := box23817_8_gram57_run64Rows.map Grid.ofRows
private theorem box23817_8_gram57_run64_eq : (box23817_8_gram57_run32.bind (run row23817Orientation.signs 14 0xb1a4ba93b193b963916363b2b382a372a172916271328271b261b321)) = box23817_8_gram57_run64 := by decide +kernel

private theorem box23817_8_gram57_run : box23817_8_gram56_left.bind (run row23817Orientation.signs 78 0xb1a4ba93b193b963916363b2b382a372a172916271328271b261b32173b8a395a584a284a87454b392b382b342b3b193b963b263a54384b243b2b3829162b732b5328532813282718461746142618621b32164b0b9609160716073b885b6a57692b382b390b3b083b963b263b382a372b362b162b062635261526052b732b532b132813280328271405176215421b321732153214321502171203210) = box23817_8_gram57_run64 :=
  run_from_eq row23817Orientation.signs 32 46 0xb1a4ba93b193b963916363b2b382a372a172916271328271b261b32173b8a395a584a284a87454b392b382b342b3b193b963b263a54384b243b2b3829162b732b5328532813282718461746142618621b32164b0b9609160716073b885b6a57692b382b390b3b083b963b263b382a372b362b162b062635261526052b732b532b132813280328271405176215421b321732153214321502171203210 box23817_8_gram57_run0_eq (run_from_eq row23817Orientation.signs 32 14 0xb1a4ba93b193b963916363b2b382a372a172916271328271b261b32173b8a395a584a284a87454b392b382b342b3b193b963b263a54384b243b2b3829162b732b5328532813282718461746142618621b32164b0b9609160716073b8 box23817_8_gram57_run32_eq (box23817_8_gram57_run64_eq))

def box23817_8_gram57 : Tree 12 := .close 78 0xb1a4ba93b193b963916363b2b382a372a172916271328271b261b32173b8a395a584a284a87454b392b382b342b3b193b963b263a54384b243b2b3829162b732b5328532813282718461746142618621b32164b0b9609160716073b885b6a57692b382b390b3b083b963b263b382a372b362b162b062635261526052b732b532b132813280328271405176215421b321732153214321502171203210
private theorem box23817_8_gram57_checked : box23817_8_gram57.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram56_left = true :=
  Tree.checkToFrom_close_eq box23817_8_gram57_run (by decide +kernel)

private def box23817_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram56_right.bind (run row23817Orientation.signs 32 0xa087a096a076a895a875a675a584a87498b395b385b354b390b380b3b96384b2b38263528532753254328032703282718461746154614361426186217621b321532164b043b0b960956021307120321073b8a57685b382b390b3b083b963b263b382b362b162b062635261526052b732b5328032827140517621b321732153215021213071203210))).map Grid.toRows)
private def box23817_8_gram58_run0 : Option (Grid 12) := box23817_8_gram58_run0Rows.map Grid.ofRows
private theorem box23817_8_gram58_run0_eq : (box23817_8_gram56_right.bind (run row23817Orientation.signs 32 0xa087a096a076a895a875a675a584a87498b395b385b354b390b380b3b96384b2b38263528532753254328032703282718461746154614361426186217621b321532164b043b0b960956021307120321073b8a57685b382b390b3b083b963b263b382b362b162b062635261526052b732b5328032827140517621b321732153215021213071203210)) = box23817_8_gram58_run0 := by decide +kernel

private def box23817_8_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram58_run0.bind (run row23817Orientation.signs 32 0xa087a096a076a895a875a675a584a87498b395b385b354b390b380b3b96384b2b38263528532753254328032703282718461746154614361426186217621b321532164b043b0b960))).map Grid.toRows)
private def box23817_8_gram58_run32 : Option (Grid 12) := box23817_8_gram58_run32Rows.map Grid.ofRows
private theorem box23817_8_gram58_run32_eq : (box23817_8_gram58_run0.bind (run row23817Orientation.signs 32 0xa087a096a076a895a875a675a584a87498b395b385b354b390b380b3b96384b2b38263528532753254328032703282718461746154614361426186217621b321532164b043b0b960)) = box23817_8_gram58_run32 := by decide +kernel

private def box23817_8_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_8_gram58_run32.bind (run row23817Orientation.signs 4 0xa087a096a076a895))).map Grid.toRows)
private def box23817_8_gram58_run64 : Option (Grid 12) := box23817_8_gram58_run64Rows.map Grid.ofRows
private theorem box23817_8_gram58_run64_eq : (box23817_8_gram58_run32.bind (run row23817Orientation.signs 4 0xa087a096a076a895)) = box23817_8_gram58_run64 := by decide +kernel

private theorem box23817_8_gram58_run : box23817_8_gram56_right.bind (run row23817Orientation.signs 68 0xa087a096a076a895a875a675a584a87498b395b385b354b390b380b3b96384b2b38263528532753254328032703282718461746154614361426186217621b321532164b043b0b960956021307120321073b8a57685b382b390b3b083b963b263b382b362b162b062635261526052b732b5328032827140517621b321732153215021213071203210) = box23817_8_gram58_run64 :=
  run_from_eq row23817Orientation.signs 32 36 0xa087a096a076a895a875a675a584a87498b395b385b354b390b380b3b96384b2b38263528532753254328032703282718461746154614361426186217621b321532164b043b0b960956021307120321073b8a57685b382b390b3b083b963b263b382b362b162b062635261526052b732b5328032827140517621b321732153215021213071203210 box23817_8_gram58_run0_eq (run_from_eq row23817Orientation.signs 32 4 0xa087a096a076a895a875a675a584a87498b395b385b354b390b380b3b96384b2b38263528532753254328032703282718461746154614361426186217621b321532164b043b0b960 box23817_8_gram58_run32_eq (box23817_8_gram58_run64_eq))

def box23817_8_gram58 : Tree 12 := .close 68 0xa087a096a076a895a875a675a584a87498b395b385b354b390b380b3b96384b2b38263528532753254328032703282718461746154614361426186217621b321532164b043b0b960956021307120321073b8a57685b382b390b3b083b963b263b382b362b162b062635261526052b732b5328032827140517621b321732153215021213071203210
private theorem box23817_8_gram58_checked : box23817_8_gram58.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram56_right = true :=
  Tree.checkToFrom_close_eq box23817_8_gram58_run (by decide +kernel)

def box23817_8_gram56 : Tree 12 := .split 4 0xb382827173207120 1 2 (93254990809796) box23817_8_gram57 box23817_8_gram58
private theorem box23817_8_gram56_checked : box23817_8_gram56.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram50_right = true :=
  Tree.checkToFrom_split_eq box23817_8_gram56_run box23817_8_gram56_left_eq box23817_8_gram56_right_eq box23817_8_gram57_checked box23817_8_gram58_checked

def box23817_8_gram50 : Tree 12 := .split 13 0x4251213032105461426121303210b16261522130321021303210 0 7 (188629634969160) box23817_8_gram51 box23817_8_gram56
theorem box23817_8_gram50_checked : box23817_8_gram50.checkToFrom row23817Orientation.signs (fun _ => false) box23817_8_gram38_right = true :=
  Tree.checkToFrom_split_eq box23817_8_gram50_run box23817_8_gram50_left_eq box23817_8_gram50_right_eq box23817_8_gram51_checked box23817_8_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
