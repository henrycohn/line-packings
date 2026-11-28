module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box11.Bounds

/-! # Gram checks for row 23817 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23817_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_11_gram11_right.bind (run row23817Orientation.signs 10 0x4251213032105461426161522130321021303210))).map Grid.toRows)
private def box23817_11_gram31_run0 : Option (Grid 12) := box23817_11_gram31_run0Rows.map Grid.ofRows
private theorem box23817_11_gram31_run0_eq : (box23817_11_gram11_right.bind (run row23817Orientation.signs 10 0x4251213032105461426161522130321021303210)) = box23817_11_gram31_run0 := by decide +kernel

private theorem box23817_11_gram31_run : box23817_11_gram11_right.bind (run row23817Orientation.signs 10 0x4251213032105461426161522130321021303210) = box23817_11_gram31_run0 :=
  box23817_11_gram31_run0_eq

private def box23817_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_11_gram31_run0 0 0 0 7 (153401672020373) false).map Grid.toRows)
private def box23817_11_gram31_left : Option (Grid 12) := box23817_11_gram31_leftRows.map Grid.ofRows
private theorem box23817_11_gram31_left_eq : splitChild? row23817Orientation.signs box23817_11_gram31_run0 0 0 0 7 (153401672020373) false = box23817_11_gram31_left := by decide +kernel

private def box23817_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_11_gram31_run0 0 0 0 7 (153401672020373) true).map Grid.toRows)
private def box23817_11_gram31_right : Option (Grid 12) := box23817_11_gram31_rightRows.map Grid.ofRows
private theorem box23817_11_gram31_right_eq : splitChild? row23817Orientation.signs box23817_11_gram31_run0 0 0 0 7 (153401672020373) true = box23817_11_gram31_right := by decide +kernel

private theorem box23817_11_gram32_run : box23817_11_gram31_left.bind (run row23817Orientation.signs 0 0x0) = box23817_11_gram31_left :=
  run_from_zero row23817Orientation.signs 0 box23817_11_gram31_left

private def box23817_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_11_gram31_left 0 0 1 2 (95527422275460) false).map Grid.toRows)
private def box23817_11_gram32_left : Option (Grid 12) := box23817_11_gram32_leftRows.map Grid.ofRows
private theorem box23817_11_gram32_left_eq : splitChild? row23817Orientation.signs box23817_11_gram31_left 0 0 1 2 (95527422275460) false = box23817_11_gram32_left := by decide +kernel

private def box23817_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_11_gram31_left 0 0 1 2 (95527422275460) true).map Grid.toRows)
private def box23817_11_gram32_right : Option (Grid 12) := box23817_11_gram32_rightRows.map Grid.ofRows
private theorem box23817_11_gram32_right_eq : splitChild? row23817Orientation.signs box23817_11_gram31_left 0 0 1 2 (95527422275460) true = box23817_11_gram32_right := by decide +kernel

private def box23817_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_11_gram32_left.bind (run row23817Orientation.signs 32 0x6394432194a064a0a690a0769043a67143614261a061406194a064a0a690a640a176a076a061a690a076a071a641a176a6417621642164b0b062635261526052713242514051542153214321502171203210))).map Grid.toRows)
private def box23817_11_gram33_run0 : Option (Grid 12) := box23817_11_gram33_run0Rows.map Grid.ofRows
private theorem box23817_11_gram33_run0_eq : (box23817_11_gram32_left.bind (run row23817Orientation.signs 32 0x6394432194a064a0a690a0769043a67143614261a061406194a064a0a690a640a176a076a061a690a076a071a641a176a6417621642164b0b062635261526052713242514051542153214321502171203210)) = box23817_11_gram33_run0 := by decide +kernel

private def box23817_11_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_11_gram33_run0.bind (run row23817Orientation.signs 9 0x6394432194a064a0a690a0769043a6714361))).map Grid.toRows)
private def box23817_11_gram33_run32 : Option (Grid 12) := box23817_11_gram33_run32Rows.map Grid.ofRows
private theorem box23817_11_gram33_run32_eq : (box23817_11_gram33_run0.bind (run row23817Orientation.signs 9 0x6394432194a064a0a690a0769043a6714361)) = box23817_11_gram33_run32 := by decide +kernel

private theorem box23817_11_gram33_run : box23817_11_gram32_left.bind (run row23817Orientation.signs 41 0x6394432194a064a0a690a0769043a67143614261a061406194a064a0a690a640a176a076a061a690a076a071a641a176a6417621642164b0b062635261526052713242514051542153214321502171203210) = box23817_11_gram33_run32 :=
  run_from_eq row23817Orientation.signs 32 9 0x6394432194a064a0a690a0769043a67143614261a061406194a064a0a690a640a176a076a061a690a076a071a641a176a6417621642164b0b062635261526052713242514051542153214321502171203210 box23817_11_gram33_run0_eq (box23817_11_gram33_run32_eq)

def box23817_11_gram33 : Tree 12 := .close 41 0x6394432194a064a0a690a0769043a67143614261a061406194a064a0a690a640a176a076a061a690a076a071a641a176a6417621642164b0b062635261526052713242514051542153214321502171203210
private theorem box23817_11_gram33_checked : box23817_11_gram33.checkToFrom row23817Orientation.signs (fun _ => false) box23817_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box23817_11_gram33_run (by decide +kernel)

private def box23817_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_11_gram32_right.bind (run row23817Orientation.signs 20 0x73107385853275327132537182718231703173213210738575327132853173215321213071203210))).map Grid.toRows)
private def box23817_11_gram34_run0 : Option (Grid 12) := box23817_11_gram34_run0Rows.map Grid.ofRows
private theorem box23817_11_gram34_run0_eq : (box23817_11_gram32_right.bind (run row23817Orientation.signs 20 0x73107385853275327132537182718231703173213210738575327132853173215321213071203210)) = box23817_11_gram34_run0 := by decide +kernel

private theorem box23817_11_gram34_run : box23817_11_gram32_right.bind (run row23817Orientation.signs 20 0x73107385853275327132537182718231703173213210738575327132853173215321213071203210) = box23817_11_gram34_run0 :=
  box23817_11_gram34_run0_eq

def box23817_11_gram34 : Tree 12 := .close 20 0x73107385853275327132537182718231703173213210738575327132853173215321213071203210
private theorem box23817_11_gram34_checked : box23817_11_gram34.checkToFrom row23817Orientation.signs (fun _ => false) box23817_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box23817_11_gram34_run (by decide +kernel)

def box23817_11_gram32 : Tree 12 := .split 0 0x0 1 2 (95527422275460) box23817_11_gram33 box23817_11_gram34
private theorem box23817_11_gram32_checked : box23817_11_gram32.checkToFrom row23817Orientation.signs (fun _ => false) box23817_11_gram31_left = true :=
  Tree.checkToFrom_split_eq box23817_11_gram32_run box23817_11_gram32_left_eq box23817_11_gram32_right_eq box23817_11_gram33_checked box23817_11_gram34_checked

private theorem box23817_11_gram35_run : box23817_11_gram31_right.bind (run row23817Orientation.signs 0 0x0) = box23817_11_gram31_right :=
  run_from_zero row23817Orientation.signs 0 box23817_11_gram31_right

private def box23817_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_11_gram31_right 0 0 1 2 (95527422275460) false).map Grid.toRows)
private def box23817_11_gram35_left : Option (Grid 12) := box23817_11_gram35_leftRows.map Grid.ofRows
private theorem box23817_11_gram35_left_eq : splitChild? row23817Orientation.signs box23817_11_gram31_right 0 0 1 2 (95527422275460) false = box23817_11_gram35_left := by decide +kernel

private def box23817_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_11_gram31_right 0 0 1 2 (95527422275460) true).map Grid.toRows)
private def box23817_11_gram35_right : Option (Grid 12) := box23817_11_gram35_rightRows.map Grid.ofRows
private theorem box23817_11_gram35_right_eq : splitChild? row23817Orientation.signs box23817_11_gram31_right 0 0 1 2 (95527422275460) true = box23817_11_gram35_right := by decide +kernel

private def box23817_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_11_gram35_left.bind (run row23817Orientation.signs 21 0xa641a176a641a17643214261a6417621642164b0b0626152605242514051542173215321502171203210))).map Grid.toRows)
private def box23817_11_gram36_run0 : Option (Grid 12) := box23817_11_gram36_run0Rows.map Grid.ofRows
private theorem box23817_11_gram36_run0_eq : (box23817_11_gram35_left.bind (run row23817Orientation.signs 21 0xa641a176a641a17643214261a6417621642164b0b0626152605242514051542173215321502171203210)) = box23817_11_gram36_run0 := by decide +kernel

private theorem box23817_11_gram36_run : box23817_11_gram35_left.bind (run row23817Orientation.signs 21 0xa641a176a641a17643214261a6417621642164b0b0626152605242514051542173215321502171203210) = box23817_11_gram36_run0 :=
  box23817_11_gram36_run0_eq

private def box23817_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_11_gram36_run0 0 0 0 7 (162538245687262) false).map Grid.toRows)
private def box23817_11_gram36_left : Option (Grid 12) := box23817_11_gram36_leftRows.map Grid.ofRows
private theorem box23817_11_gram36_left_eq : splitChild? row23817Orientation.signs box23817_11_gram36_run0 0 0 0 7 (162538245687262) false = box23817_11_gram36_left := by decide +kernel

private def box23817_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_11_gram36_run0 0 0 0 7 (162538245687262) true).map Grid.toRows)
private def box23817_11_gram36_right : Option (Grid 12) := box23817_11_gram36_rightRows.map Grid.ofRows
private theorem box23817_11_gram36_right_eq : splitChild? row23817Orientation.signs box23817_11_gram36_run0 0 0 0 7 (162538245687262) true = box23817_11_gram36_right := by decide +kernel

private def box23817_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_11_gram36_left.bind (run row23817Orientation.signs 26 0xa064a061406164a0a690a640a176a0769043a061406194a064a0a690a640a0769043a06194a0a690a076a690a076a07176217120))).map Grid.toRows)
private def box23817_11_gram37_run0 : Option (Grid 12) := box23817_11_gram37_run0Rows.map Grid.ofRows
private theorem box23817_11_gram37_run0_eq : (box23817_11_gram36_left.bind (run row23817Orientation.signs 26 0xa064a061406164a0a690a640a176a0769043a061406194a064a0a690a640a0769043a06194a0a690a076a690a076a07176217120)) = box23817_11_gram37_run0 := by decide +kernel

private theorem box23817_11_gram37_run : box23817_11_gram36_left.bind (run row23817Orientation.signs 26 0xa064a061406164a0a690a640a176a0769043a061406194a064a0a690a640a0769043a06194a0a690a076a690a076a07176217120) = box23817_11_gram37_run0 :=
  box23817_11_gram37_run0_eq

def box23817_11_gram37 : Tree 12 := .close 26 0xa064a061406164a0a690a640a176a0769043a061406194a064a0a690a640a0769043a06194a0a690a076a690a076a07176217120
private theorem box23817_11_gram37_checked : box23817_11_gram37.checkToFrom row23817Orientation.signs (fun _ => false) box23817_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box23817_11_gram37_run (by decide +kernel)

private def box23817_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_11_gram36_right.bind (run row23817Orientation.signs 32 0xa690a64040a6a07676a5a09490434061a541432194a064a0a6909460a640a176a07690434261a0614061432194a064a0a690a640a07690434261406194a064a0a690a640a076a690a076a690a0767532a07176217120))).map Grid.toRows)
private def box23817_11_gram38_run0 : Option (Grid 12) := box23817_11_gram38_run0Rows.map Grid.ofRows
private theorem box23817_11_gram38_run0_eq : (box23817_11_gram36_right.bind (run row23817Orientation.signs 32 0xa690a64040a6a07676a5a09490434061a541432194a064a0a6909460a640a176a07690434261a0614061432194a064a0a690a640a07690434261406194a064a0a690a640a076a690a076a690a0767532a07176217120)) = box23817_11_gram38_run0 := by decide +kernel

private def box23817_11_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_11_gram38_run0.bind (run row23817Orientation.signs 11 0xa690a64040a6a07676a5a09490434061a541432194a0))).map Grid.toRows)
private def box23817_11_gram38_run32 : Option (Grid 12) := box23817_11_gram38_run32Rows.map Grid.ofRows
private theorem box23817_11_gram38_run32_eq : (box23817_11_gram38_run0.bind (run row23817Orientation.signs 11 0xa690a64040a6a07676a5a09490434061a541432194a0)) = box23817_11_gram38_run32 := by decide +kernel

private theorem box23817_11_gram38_run : box23817_11_gram36_right.bind (run row23817Orientation.signs 43 0xa690a64040a6a07676a5a09490434061a541432194a064a0a6909460a640a176a07690434261a0614061432194a064a0a690a640a07690434261406194a064a0a690a640a076a690a076a690a0767532a07176217120) = box23817_11_gram38_run32 :=
  run_from_eq row23817Orientation.signs 32 11 0xa690a64040a6a07676a5a09490434061a541432194a064a0a6909460a640a176a07690434261a0614061432194a064a0a690a640a07690434261406194a064a0a690a640a076a690a076a690a0767532a07176217120 box23817_11_gram38_run0_eq (box23817_11_gram38_run32_eq)

def box23817_11_gram38 : Tree 12 := .close 43 0xa690a64040a6a07676a5a09490434061a541432194a064a0a6909460a640a176a07690434261a0614061432194a064a0a690a640a07690434261406194a064a0a690a640a076a690a076a690a0767532a07176217120
private theorem box23817_11_gram38_checked : box23817_11_gram38.checkToFrom row23817Orientation.signs (fun _ => false) box23817_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box23817_11_gram38_run (by decide +kernel)

def box23817_11_gram36 : Tree 12 := .split 21 0xa641a176a641a17643214261a6417621642164b0b0626152605242514051542173215321502171203210 0 7 (162538245687262) box23817_11_gram37 box23817_11_gram38
private theorem box23817_11_gram36_checked : box23817_11_gram36.checkToFrom row23817Orientation.signs (fun _ => false) box23817_11_gram35_left = true :=
  Tree.checkToFrom_split_eq box23817_11_gram36_run box23817_11_gram36_left_eq box23817_11_gram36_right_eq box23817_11_gram37_checked box23817_11_gram38_checked

private def box23817_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_11_gram35_right.bind (run row23817Orientation.signs 32 0xa690a640a096a0769043605240614051762164214321502194a064a0a690a64021303210a0766152605276216421a690213071203210a07671324261a06142514051a641502164b021303210a17673854061a641853176215421532164b0213071203210b0626152605275325021213073203210))).map Grid.toRows)
private def box23817_11_gram39_run0 : Option (Grid 12) := box23817_11_gram39_run0Rows.map Grid.ofRows
private theorem box23817_11_gram39_run0_eq : (box23817_11_gram35_right.bind (run row23817Orientation.signs 32 0xa690a640a096a0769043605240614051762164214321502194a064a0a690a64021303210a0766152605276216421a690213071203210a07671324261a06142514051a641502164b021303210a17673854061a641853176215421532164b0213071203210b0626152605275325021213073203210)) = box23817_11_gram39_run0 := by decide +kernel

private def box23817_11_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_11_gram39_run0.bind (run row23817Orientation.signs 26 0xa690a640a096a0769043605240614051762164214321502194a064a0a690a64021303210a0766152605276216421a69021307120))).map Grid.toRows)
private def box23817_11_gram39_run32 : Option (Grid 12) := box23817_11_gram39_run32Rows.map Grid.ofRows
private theorem box23817_11_gram39_run32_eq : (box23817_11_gram39_run0.bind (run row23817Orientation.signs 26 0xa690a640a096a0769043605240614051762164214321502194a064a0a690a64021303210a0766152605276216421a69021307120)) = box23817_11_gram39_run32 := by decide +kernel

private theorem box23817_11_gram39_run : box23817_11_gram35_right.bind (run row23817Orientation.signs 58 0xa690a640a096a0769043605240614051762164214321502194a064a0a690a64021303210a0766152605276216421a690213071203210a07671324261a06142514051a641502164b021303210a17673854061a641853176215421532164b0213071203210b0626152605275325021213073203210) = box23817_11_gram39_run32 :=
  run_from_eq row23817Orientation.signs 32 26 0xa690a640a096a0769043605240614051762164214321502194a064a0a690a64021303210a0766152605276216421a690213071203210a07671324261a06142514051a641502164b021303210a17673854061a641853176215421532164b0213071203210b0626152605275325021213073203210 box23817_11_gram39_run0_eq (box23817_11_gram39_run32_eq)

def box23817_11_gram39 : Tree 12 := .close 58 0xa690a640a096a0769043605240614051762164214321502194a064a0a690a64021303210a0766152605276216421a690213071203210a07671324261a06142514051a641502164b021303210a17673854061a641853176215421532164b0213071203210b0626152605275325021213073203210
private theorem box23817_11_gram39_checked : box23817_11_gram39.checkToFrom row23817Orientation.signs (fun _ => false) box23817_11_gram35_right = true :=
  Tree.checkToFrom_close_eq box23817_11_gram39_run (by decide +kernel)

def box23817_11_gram35 : Tree 12 := .split 0 0x0 1 2 (95527422275460) box23817_11_gram36 box23817_11_gram39
private theorem box23817_11_gram35_checked : box23817_11_gram35.checkToFrom row23817Orientation.signs (fun _ => false) box23817_11_gram31_right = true :=
  Tree.checkToFrom_split_eq box23817_11_gram35_run box23817_11_gram35_left_eq box23817_11_gram35_right_eq box23817_11_gram36_checked box23817_11_gram39_checked

def box23817_11_gram31 : Tree 12 := .split 10 0x4251213032105461426161522130321021303210 0 7 (153401672020373) box23817_11_gram32 box23817_11_gram35
theorem box23817_11_gram31_checked : box23817_11_gram31.checkToFrom row23817Orientation.signs (fun _ => false) box23817_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box23817_11_gram31_run box23817_11_gram31_left_eq box23817_11_gram31_right_eq box23817_11_gram32_checked box23817_11_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
