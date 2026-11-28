module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10459 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10459_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10459Pattern row10459Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box10459_12_start : Option (Grid 12) := box10459_12_startRows.map Grid.ofRows
private theorem box10459_12_start_eq : (some (angleStart row10459Pattern row10459Cuts (208221114021707, 208590549928640))) = box10459_12_start := by decide +kernel

private def box10459_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_12_start.bind (run row10459Orientation.signs 4 0x2130b3a8a0833270))).map Grid.toRows)
private def box10459_12_gram0_run0 : Option (Grid 12) := box10459_12_gram0_run0Rows.map Grid.ofRows
private theorem box10459_12_gram0_run0_eq : (box10459_12_start.bind (run row10459Orientation.signs 4 0x2130b3a8a0833270)) = box10459_12_gram0_run0 := by decide +kernel

private theorem box10459_12_gram0_run : box10459_12_start.bind (run row10459Orientation.signs 4 0x2130b3a8a0833270) = box10459_12_gram0_run0 :=
  box10459_12_gram0_run0_eq

private def box10459_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_12_gram0_run0 0 0 4 7 (-119846913165763) false).map Grid.toRows)
private def box10459_12_gram0_left : Option (Grid 12) := box10459_12_gram0_leftRows.map Grid.ofRows
private theorem box10459_12_gram0_left_eq : splitChild? row10459Orientation.signs box10459_12_gram0_run0 0 0 4 7 (-119846913165763) false = box10459_12_gram0_left := by decide +kernel

private def box10459_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_12_gram0_run0 0 0 4 7 (-119846913165763) true).map Grid.toRows)
private def box10459_12_gram0_right : Option (Grid 12) := box10459_12_gram0_rightRows.map Grid.ofRows
private theorem box10459_12_gram0_right_eq : splitChild? row10459Orientation.signs box10459_12_gram0_run0 0 0 4 7 (-119846913165763) true = box10459_12_gram0_right := by decide +kernel

private def box10459_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_12_gram0_left.bind (run row10459Orientation.signs 5 0x75a474a554a774a554a7))).map Grid.toRows)
private def box10459_12_gram1_run0 : Option (Grid 12) := box10459_12_gram1_run0Rows.map Grid.ofRows
private theorem box10459_12_gram1_run0_eq : (box10459_12_gram0_left.bind (run row10459Orientation.signs 5 0x75a474a554a774a554a7)) = box10459_12_gram1_run0 := by decide +kernel

private theorem box10459_12_gram1_run : box10459_12_gram0_left.bind (run row10459Orientation.signs 5 0x75a474a554a774a554a7) = box10459_12_gram1_run0 :=
  box10459_12_gram1_run0_eq

def box10459_12_gram1 : Tree 12 := .close 5 0x75a474a554a774a554a7
private theorem box10459_12_gram1_checked : box10459_12_gram1.checkToFrom row10459Orientation.signs (fun _ => false) box10459_12_gram0_left = true :=
  Tree.checkToFrom_close_eq box10459_12_gram1_run (by decide +kernel)

private def box10459_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_12_gram0_right.bind (run row10459Orientation.signs 4 0x4031438040314380))).map Grid.toRows)
private def box10459_12_gram2_run0 : Option (Grid 12) := box10459_12_gram2_run0Rows.map Grid.ofRows
private theorem box10459_12_gram2_run0_eq : (box10459_12_gram0_right.bind (run row10459Orientation.signs 4 0x4031438040314380)) = box10459_12_gram2_run0 := by decide +kernel

private theorem box10459_12_gram2_run : box10459_12_gram0_right.bind (run row10459Orientation.signs 4 0x4031438040314380) = box10459_12_gram2_run0 :=
  box10459_12_gram2_run0_eq

private def box10459_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_12_gram2_run0 0 0 3 4 (98204838982913) false).map Grid.toRows)
private def box10459_12_gram2_left : Option (Grid 12) := box10459_12_gram2_leftRows.map Grid.ofRows
private theorem box10459_12_gram2_left_eq : splitChild? row10459Orientation.signs box10459_12_gram2_run0 0 0 3 4 (98204838982913) false = box10459_12_gram2_left := by decide +kernel

private def box10459_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_12_gram2_run0 0 0 3 4 (98204838982913) true).map Grid.toRows)
private def box10459_12_gram2_right : Option (Grid 12) := box10459_12_gram2_rightRows.map Grid.ofRows
private theorem box10459_12_gram2_right_eq : splitChild? row10459Orientation.signs box10459_12_gram2_run0 0 0 3 4 (98204838982913) true = box10459_12_gram2_right := by decide +kernel

private def box10459_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_12_gram2_left.bind (run row10459Orientation.signs 3 0x438040314380))).map Grid.toRows)
private def box10459_12_gram3_run0 : Option (Grid 12) := box10459_12_gram3_run0Rows.map Grid.ofRows
private theorem box10459_12_gram3_run0_eq : (box10459_12_gram2_left.bind (run row10459Orientation.signs 3 0x438040314380)) = box10459_12_gram3_run0 := by decide +kernel

private theorem box10459_12_gram3_run : box10459_12_gram2_left.bind (run row10459Orientation.signs 3 0x438040314380) = box10459_12_gram3_run0 :=
  box10459_12_gram3_run0_eq

private def box10459_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_12_gram3_run0 0 0 4 7 (-82507216272715) false).map Grid.toRows)
private def box10459_12_gram3_left : Option (Grid 12) := box10459_12_gram3_leftRows.map Grid.ofRows
private theorem box10459_12_gram3_left_eq : splitChild? row10459Orientation.signs box10459_12_gram3_run0 0 0 4 7 (-82507216272715) false = box10459_12_gram3_left := by decide +kernel

private def box10459_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_12_gram3_run0 0 0 4 7 (-82507216272715) true).map Grid.toRows)
private def box10459_12_gram3_right : Option (Grid 12) := box10459_12_gram3_rightRows.map Grid.ofRows
private theorem box10459_12_gram3_right_eq : splitChild? row10459Orientation.signs box10459_12_gram3_run0 0 0 4 7 (-82507216272715) true = box10459_12_gram3_right := by decide +kernel

private def box10459_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_12_gram3_left.bind (run row10459Orientation.signs 4 0xb795a054705454a7))).map Grid.toRows)
private def box10459_12_gram4_run0 : Option (Grid 12) := box10459_12_gram4_run0Rows.map Grid.ofRows
private theorem box10459_12_gram4_run0_eq : (box10459_12_gram3_left.bind (run row10459Orientation.signs 4 0xb795a054705454a7)) = box10459_12_gram4_run0 := by decide +kernel

private theorem box10459_12_gram4_run : box10459_12_gram3_left.bind (run row10459Orientation.signs 4 0xb795a054705454a7) = box10459_12_gram4_run0 :=
  box10459_12_gram4_run0_eq

private def box10459_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_12_gram4_run0 0 0 3 4 (74642141527486) false).map Grid.toRows)
private def box10459_12_gram4_left : Option (Grid 12) := box10459_12_gram4_leftRows.map Grid.ofRows
private theorem box10459_12_gram4_left_eq : splitChild? row10459Orientation.signs box10459_12_gram4_run0 0 0 3 4 (74642141527486) false = box10459_12_gram4_left := by decide +kernel

private def box10459_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_12_gram4_run0 0 0 3 4 (74642141527486) true).map Grid.toRows)
private def box10459_12_gram4_right : Option (Grid 12) := box10459_12_gram4_rightRows.map Grid.ofRows
private theorem box10459_12_gram4_right_eq : splitChild? row10459Orientation.signs box10459_12_gram4_run0 0 0 3 4 (74642141527486) true = box10459_12_gram4_right := by decide +kernel

private def box10459_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_12_gram4_left.bind (run row10459Orientation.signs 30 0x2130b3a84273a84032404210a043704343802130803132404273b07381434380b3a8825480434380a840854042105074708340838743a04380434031))).map Grid.toRows)
private def box10459_12_gram5_run0 : Option (Grid 12) := box10459_12_gram5_run0Rows.map Grid.ofRows
private theorem box10459_12_gram5_run0_eq : (box10459_12_gram4_left.bind (run row10459Orientation.signs 30 0x2130b3a84273a84032404210a043704343802130803132404273b07381434380b3a8825480434380a840854042105074708340838743a04380434031)) = box10459_12_gram5_run0 := by decide +kernel

private theorem box10459_12_gram5_run : box10459_12_gram4_left.bind (run row10459Orientation.signs 30 0x2130b3a84273a84032404210a043704343802130803132404273b07381434380b3a8825480434380a840854042105074708340838743a04380434031) = box10459_12_gram5_run0 :=
  box10459_12_gram5_run0_eq

private def box10459_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_12_gram5_run0 0 0 4 7 (-101177064719239) false).map Grid.toRows)
private def box10459_12_gram5_left : Option (Grid 12) := box10459_12_gram5_leftRows.map Grid.ofRows
private theorem box10459_12_gram5_left_eq : splitChild? row10459Orientation.signs box10459_12_gram5_run0 0 0 4 7 (-101177064719239) false = box10459_12_gram5_left := by decide +kernel

private def box10459_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_12_gram5_run0 0 0 4 7 (-101177064719239) true).map Grid.toRows)
private def box10459_12_gram5_right : Option (Grid 12) := box10459_12_gram5_rightRows.map Grid.ofRows
private theorem box10459_12_gram5_right_eq : splitChild? row10459Orientation.signs box10459_12_gram5_run0 0 0 4 7 (-101177064719239) true = box10459_12_gram5_right := by decide +kernel

private def box10459_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_12_gram5_left.bind (run row10459Orientation.signs 32 0xb084b482b452b05250428241423142802130321054a7b287218782b574a5b785b2a38271874085403240214071302130b3a854a7a3745074a25470834273874332404210))).map Grid.toRows)
private def box10459_12_gram6_run0 : Option (Grid 12) := box10459_12_gram6_run0Rows.map Grid.ofRows
private theorem box10459_12_gram6_run0_eq : (box10459_12_gram5_left.bind (run row10459Orientation.signs 32 0xb084b482b452b05250428241423142802130321054a7b287218782b574a5b785b2a38271874085403240214071302130b3a854a7a3745074a25470834273874332404210)) = box10459_12_gram6_run0 := by decide +kernel

private def box10459_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_12_gram6_run0.bind (run row10459Orientation.signs 2 0xb084b482))).map Grid.toRows)
private def box10459_12_gram6_run32 : Option (Grid 12) := box10459_12_gram6_run32Rows.map Grid.ofRows
private theorem box10459_12_gram6_run32_eq : (box10459_12_gram6_run0.bind (run row10459Orientation.signs 2 0xb084b482)) = box10459_12_gram6_run32 := by decide +kernel

private theorem box10459_12_gram6_run : box10459_12_gram5_left.bind (run row10459Orientation.signs 34 0xb084b482b452b05250428241423142802130321054a7b287218782b574a5b785b2a38271874085403240214071302130b3a854a7a3745074a25470834273874332404210) = box10459_12_gram6_run32 :=
  run_from_eq row10459Orientation.signs 32 2 0xb084b482b452b05250428241423142802130321054a7b287218782b574a5b785b2a38271874085403240214071302130b3a854a7a3745074a25470834273874332404210 box10459_12_gram6_run0_eq (box10459_12_gram6_run32_eq)

def box10459_12_gram6 : Tree 12 := .close 34 0xb084b482b452b05250428241423142802130321054a7b287218782b574a5b785b2a38271874085403240214071302130b3a854a7a3745074a25470834273874332404210
private theorem box10459_12_gram6_checked : box10459_12_gram6.checkToFrom row10459Orientation.signs (fun _ => false) box10459_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box10459_12_gram6_run (by decide +kernel)

private def box10459_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_12_gram5_right.bind (run row10459Orientation.signs 20 0xba80a840a0b8b0a8b052b271a8402130b7959574a0745074b1837183708387437043874032404210))).map Grid.toRows)
private def box10459_12_gram7_run0 : Option (Grid 12) := box10459_12_gram7_run0Rows.map Grid.ofRows
private theorem box10459_12_gram7_run0_eq : (box10459_12_gram5_right.bind (run row10459Orientation.signs 20 0xba80a840a0b8b0a8b052b271a8402130b7959574a0745074b1837183708387437043874032404210)) = box10459_12_gram7_run0 := by decide +kernel

private theorem box10459_12_gram7_run : box10459_12_gram5_right.bind (run row10459Orientation.signs 20 0xba80a840a0b8b0a8b052b271a8402130b7959574a0745074b1837183708387437043874032404210) = box10459_12_gram7_run0 :=
  box10459_12_gram7_run0_eq

def box10459_12_gram7 : Tree 12 := .close 20 0xba80a840a0b8b0a8b052b271a8402130b7959574a0745074b1837183708387437043874032404210
private theorem box10459_12_gram7_checked : box10459_12_gram7.checkToFrom row10459Orientation.signs (fun _ => false) box10459_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box10459_12_gram7_run (by decide +kernel)

def box10459_12_gram5 : Tree 12 := .split 30 0x2130b3a84273a84032404210a043704343802130803132404273b07381434380b3a8825480434380a840854042105074708340838743a04380434031 4 7 (-101177064719239) box10459_12_gram6 box10459_12_gram7
private theorem box10459_12_gram5_checked : box10459_12_gram5.checkToFrom row10459Orientation.signs (fun _ => false) box10459_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box10459_12_gram5_run box10459_12_gram5_left_eq box10459_12_gram5_right_eq box10459_12_gram6_checked box10459_12_gram7_checked

private def box10459_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_12_gram4_right.bind (run row10459Orientation.signs 22 0x82313240b3a84231a8402130a07470323240423142108230213032404210427387438143a043804370434031))).map Grid.toRows)
private def box10459_12_gram8_run0 : Option (Grid 12) := box10459_12_gram8_run0Rows.map Grid.ofRows
private theorem box10459_12_gram8_run0_eq : (box10459_12_gram4_right.bind (run row10459Orientation.signs 22 0x82313240b3a84231a8402130a07470323240423142108230213032404210427387438143a043804370434031)) = box10459_12_gram8_run0 := by decide +kernel

private theorem box10459_12_gram8_run : box10459_12_gram4_right.bind (run row10459Orientation.signs 22 0x82313240b3a84231a8402130a07470323240423142108230213032404210427387438143a043804370434031) = box10459_12_gram8_run0 :=
  box10459_12_gram8_run0_eq

private def box10459_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_12_gram8_run0 0 0 4 7 (-101177064719239) false).map Grid.toRows)
private def box10459_12_gram8_left : Option (Grid 12) := box10459_12_gram8_leftRows.map Grid.ofRows
private theorem box10459_12_gram8_left_eq : splitChild? row10459Orientation.signs box10459_12_gram8_run0 0 0 4 7 (-101177064719239) false = box10459_12_gram8_left := by decide +kernel

private def box10459_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_12_gram8_run0 0 0 4 7 (-101177064719239) true).map Grid.toRows)
private def box10459_12_gram8_right : Option (Grid 12) := box10459_12_gram8_rightRows.map Grid.ofRows
private theorem box10459_12_gram8_right_eq : splitChild? row10459Orientation.signs box10459_12_gram8_run0 0 0 4 7 (-101177064719239) true = box10459_12_gram8_right := by decide +kernel

private def box10459_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_12_gram8_left.bind (run row10459Orientation.signs 27 0xb054b482b45250428241423142802130b0a854a7218782b574a5a074b2a38732703285408240324054a75074a2544273b07387437043))).map Grid.toRows)
private def box10459_12_gram9_run0 : Option (Grid 12) := box10459_12_gram9_run0Rows.map Grid.ofRows
private theorem box10459_12_gram9_run0_eq : (box10459_12_gram8_left.bind (run row10459Orientation.signs 27 0xb054b482b45250428241423142802130b0a854a7218782b574a5a074b2a38732703285408240324054a75074a2544273b07387437043)) = box10459_12_gram9_run0 := by decide +kernel

private theorem box10459_12_gram9_run : box10459_12_gram8_left.bind (run row10459Orientation.signs 27 0xb054b482b45250428241423142802130b0a854a7218782b574a5a074b2a38732703285408240324054a75074a2544273b07387437043) = box10459_12_gram9_run0 :=
  box10459_12_gram9_run0_eq

def box10459_12_gram9 : Tree 12 := .close 27 0xb054b482b45250428241423142802130b0a854a7218782b574a5a074b2a38732703285408240324054a75074a2544273b07387437043
private theorem box10459_12_gram9_checked : box10459_12_gram9.checkToFrom row10459Orientation.signs (fun _ => false) box10459_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box10459_12_gram9_run (by decide +kernel)

private def box10459_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_12_gram8_right.bind (run row10459Orientation.signs 20 0x82b58540b2a882b55074a254b2a3b073b052a8408540324054a7a0745074a2548271423187402130))).map Grid.toRows)
private def box10459_12_gram10_run0 : Option (Grid 12) := box10459_12_gram10_run0Rows.map Grid.ofRows
private theorem box10459_12_gram10_run0_eq : (box10459_12_gram8_right.bind (run row10459Orientation.signs 20 0x82b58540b2a882b55074a254b2a3b073b052a8408540324054a7a0745074a2548271423187402130)) = box10459_12_gram10_run0 := by decide +kernel

private theorem box10459_12_gram10_run : box10459_12_gram8_right.bind (run row10459Orientation.signs 20 0x82b58540b2a882b55074a254b2a3b073b052a8408540324054a7a0745074a2548271423187402130) = box10459_12_gram10_run0 :=
  box10459_12_gram10_run0_eq

private def box10459_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_12_gram10_run0 0 0 3 4 (86423490255199) false).map Grid.toRows)
private def box10459_12_gram10_left : Option (Grid 12) := box10459_12_gram10_leftRows.map Grid.ofRows
private theorem box10459_12_gram10_left_eq : splitChild? row10459Orientation.signs box10459_12_gram10_run0 0 0 3 4 (86423490255199) false = box10459_12_gram10_left := by decide +kernel

private def box10459_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_12_gram10_run0 0 0 3 4 (86423490255199) true).map Grid.toRows)
private def box10459_12_gram10_right : Option (Grid 12) := box10459_12_gram10_rightRows.map Grid.ofRows
private theorem box10459_12_gram10_right_eq : splitChild? row10459Orientation.signs box10459_12_gram10_run0 0 0 3 4 (86423490255199) true = box10459_12_gram10_right := by decide +kernel

private def box10459_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_12_gram10_left.bind (run row10459Orientation.signs 27 0x423142b0b4804280824021303210b4a8b0a8218782b5b2a342a38743b052a280a840874085403240a07450747143a043804370434031))).map Grid.toRows)
private def box10459_12_gram11_run0 : Option (Grid 12) := box10459_12_gram11_run0Rows.map Grid.ofRows
private theorem box10459_12_gram11_run0_eq : (box10459_12_gram10_left.bind (run row10459Orientation.signs 27 0x423142b0b4804280824021303210b4a8b0a8218782b5b2a342a38743b052a280a840874085403240a07450747143a043804370434031)) = box10459_12_gram11_run0 := by decide +kernel

private theorem box10459_12_gram11_run : box10459_12_gram10_left.bind (run row10459Orientation.signs 27 0x423142b0b4804280824021303210b4a8b0a8218782b5b2a342a38743b052a280a840874085403240a07450747143a043804370434031) = box10459_12_gram11_run0 :=
  box10459_12_gram11_run0_eq

def box10459_12_gram11 : Tree 12 := .close 27 0x423142b0b4804280824021303210b4a8b0a8218782b5b2a342a38743b052a280a840874085403240a07450747143a043804370434031
private theorem box10459_12_gram11_checked : box10459_12_gram11.checkToFrom row10459Orientation.signs (fun _ => false) box10459_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box10459_12_gram11_run (by decide +kernel)

private def box10459_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_12_gram10_right.bind (run row10459Orientation.signs 20 0xb084b452b05250424231b2a04280824021303210b0a82187a254427387438143a043804342314031))).map Grid.toRows)
private def box10459_12_gram12_run0 : Option (Grid 12) := box10459_12_gram12_run0Rows.map Grid.ofRows
private theorem box10459_12_gram12_run0_eq : (box10459_12_gram10_right.bind (run row10459Orientation.signs 20 0xb084b452b05250424231b2a04280824021303210b0a82187a254427387438143a043804342314031)) = box10459_12_gram12_run0 := by decide +kernel

private theorem box10459_12_gram12_run : box10459_12_gram10_right.bind (run row10459Orientation.signs 20 0xb084b452b05250424231b2a04280824021303210b0a82187a254427387438143a043804342314031) = box10459_12_gram12_run0 :=
  box10459_12_gram12_run0_eq

def box10459_12_gram12 : Tree 12 := .close 20 0xb084b452b05250424231b2a04280824021303210b0a82187a254427387438143a043804342314031
private theorem box10459_12_gram12_checked : box10459_12_gram12.checkToFrom row10459Orientation.signs (fun _ => false) box10459_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box10459_12_gram12_run (by decide +kernel)

def box10459_12_gram10 : Tree 12 := .split 20 0x82b58540b2a882b55074a254b2a3b073b052a8408540324054a7a0745074a2548271423187402130 3 4 (86423490255199) box10459_12_gram11 box10459_12_gram12
private theorem box10459_12_gram10_checked : box10459_12_gram10.checkToFrom row10459Orientation.signs (fun _ => false) box10459_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box10459_12_gram10_run box10459_12_gram10_left_eq box10459_12_gram10_right_eq box10459_12_gram11_checked box10459_12_gram12_checked

def box10459_12_gram8 : Tree 12 := .split 22 0x82313240b3a84231a8402130a07470323240423142108230213032404210427387438143a043804370434031 4 7 (-101177064719239) box10459_12_gram9 box10459_12_gram10
private theorem box10459_12_gram8_checked : box10459_12_gram8.checkToFrom row10459Orientation.signs (fun _ => false) box10459_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box10459_12_gram8_run box10459_12_gram8_left_eq box10459_12_gram8_right_eq box10459_12_gram9_checked box10459_12_gram10_checked

def box10459_12_gram4 : Tree 12 := .split 4 0xb795a054705454a7 3 4 (74642141527486) box10459_12_gram5 box10459_12_gram8
private theorem box10459_12_gram4_checked : box10459_12_gram4.checkToFrom row10459Orientation.signs (fun _ => false) box10459_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box10459_12_gram4_run box10459_12_gram4_left_eq box10459_12_gram4_right_eq box10459_12_gram5_checked box10459_12_gram8_checked

private def box10459_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_12_gram3_right.bind (run row10459Orientation.signs 17 0xb7957495b2955374823095a7a974327074957043a0547054534095a754974297a974))).map Grid.toRows)
private def box10459_12_gram13_run0 : Option (Grid 12) := box10459_12_gram13_run0Rows.map Grid.ofRows
private theorem box10459_12_gram13_run0_eq : (box10459_12_gram3_right.bind (run row10459Orientation.signs 17 0xb7957495b2955374823095a7a974327074957043a0547054534095a754974297a974)) = box10459_12_gram13_run0 := by decide +kernel

private theorem box10459_12_gram13_run : box10459_12_gram3_right.bind (run row10459Orientation.signs 17 0xb7957495b2955374823095a7a974327074957043a0547054534095a754974297a974) = box10459_12_gram13_run0 :=
  box10459_12_gram13_run0_eq

private def box10459_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_12_gram13_run0 0 0 3 4 (74642141527486) false).map Grid.toRows)
private def box10459_12_gram13_left : Option (Grid 12) := box10459_12_gram13_leftRows.map Grid.ofRows
private theorem box10459_12_gram13_left_eq : splitChild? row10459Orientation.signs box10459_12_gram13_run0 0 0 3 4 (74642141527486) false = box10459_12_gram13_left := by decide +kernel

private def box10459_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_12_gram13_run0 0 0 3 4 (74642141527486) true).map Grid.toRows)
private def box10459_12_gram13_right : Option (Grid 12) := box10459_12_gram13_rightRows.map Grid.ofRows
private theorem box10459_12_gram13_right_eq : splitChild? row10459Orientation.signs box10459_12_gram13_run0 0 0 3 4 (74642141527486) true = box10459_12_gram13_right := by decide +kernel

private def box10459_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_12_gram13_left.bind (run row10459Orientation.signs 32 0x528082508540852050b8b0a882b55074b2a370838743a2438043b052827182314380427032702170a84087408540b3a8a397b0759374a074507493547083408387438143804370434031))).map Grid.toRows)
private def box10459_12_gram14_run0 : Option (Grid 12) := box10459_12_gram14_run0Rows.map Grid.ofRows
private theorem box10459_12_gram14_run0_eq : (box10459_12_gram13_left.bind (run row10459Orientation.signs 32 0x528082508540852050b8b0a882b55074b2a370838743a2438043b052827182314380427032702170a84087408540b3a8a397b0759374a074507493547083408387438143804370434031)) = box10459_12_gram14_run0 := by decide +kernel

private def box10459_12_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_12_gram14_run0.bind (run row10459Orientation.signs 5 0x528082508540852050b8))).map Grid.toRows)
private def box10459_12_gram14_run32 : Option (Grid 12) := box10459_12_gram14_run32Rows.map Grid.ofRows
private theorem box10459_12_gram14_run32_eq : (box10459_12_gram14_run0.bind (run row10459Orientation.signs 5 0x528082508540852050b8)) = box10459_12_gram14_run32 := by decide +kernel

private theorem box10459_12_gram14_run : box10459_12_gram13_left.bind (run row10459Orientation.signs 37 0x528082508540852050b8b0a882b55074b2a370838743a2438043b052827182314380427032702170a84087408540b3a8a397b0759374a074507493547083408387438143804370434031) = box10459_12_gram14_run32 :=
  run_from_eq row10459Orientation.signs 32 5 0x528082508540852050b8b0a882b55074b2a370838743a2438043b052827182314380427032702170a84087408540b3a8a397b0759374a074507493547083408387438143804370434031 box10459_12_gram14_run0_eq (box10459_12_gram14_run32_eq)

def box10459_12_gram14 : Tree 12 := .close 37 0x528082508540852050b8b0a882b55074b2a370838743a2438043b052827182314380427032702170a84087408540b3a8a397b0759374a074507493547083408387438143804370434031
private theorem box10459_12_gram14_checked : box10459_12_gram14.checkToFrom row10459Orientation.signs (fun _ => false) box10459_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box10459_12_gram14_run (by decide +kernel)

private def box10459_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_12_gram13_right.bind (run row10459Orientation.signs 32 0x50b4b054b480b4a8b0a8b052a840a0b85043b052b27121305397b1849354b4a03240b4a8b0a8718387435043b0524271a84087405397b09590a45374a0745074935442a381437143a043804370434031))).map Grid.toRows)
private def box10459_12_gram15_run0 : Option (Grid 12) := box10459_12_gram15_run0Rows.map Grid.ofRows
private theorem box10459_12_gram15_run0_eq : (box10459_12_gram13_right.bind (run row10459Orientation.signs 32 0x50b4b054b480b4a8b0a8b052a840a0b85043b052b27121305397b1849354b4a03240b4a8b0a8718387435043b0524271a84087405397b09590a45374a0745074935442a381437143a043804370434031)) = box10459_12_gram15_run0 := by decide +kernel

private def box10459_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_12_gram15_run0.bind (run row10459Orientation.signs 8 0x50b4b054b480b4a8b0a8b052a840a0b8))).map Grid.toRows)
private def box10459_12_gram15_run32 : Option (Grid 12) := box10459_12_gram15_run32Rows.map Grid.ofRows
private theorem box10459_12_gram15_run32_eq : (box10459_12_gram15_run0.bind (run row10459Orientation.signs 8 0x50b4b054b480b4a8b0a8b052a840a0b8)) = box10459_12_gram15_run32 := by decide +kernel

private theorem box10459_12_gram15_run : box10459_12_gram13_right.bind (run row10459Orientation.signs 40 0x50b4b054b480b4a8b0a8b052a840a0b85043b052b27121305397b1849354b4a03240b4a8b0a8718387435043b0524271a84087405397b09590a45374a0745074935442a381437143a043804370434031) = box10459_12_gram15_run32 :=
  run_from_eq row10459Orientation.signs 32 8 0x50b4b054b480b4a8b0a8b052a840a0b85043b052b27121305397b1849354b4a03240b4a8b0a8718387435043b0524271a84087405397b09590a45374a0745074935442a381437143a043804370434031 box10459_12_gram15_run0_eq (box10459_12_gram15_run32_eq)

def box10459_12_gram15 : Tree 12 := .close 40 0x50b4b054b480b4a8b0a8b052a840a0b85043b052b27121305397b1849354b4a03240b4a8b0a8718387435043b0524271a84087405397b09590a45374a0745074935442a381437143a043804370434031
private theorem box10459_12_gram15_checked : box10459_12_gram15.checkToFrom row10459Orientation.signs (fun _ => false) box10459_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box10459_12_gram15_run (by decide +kernel)

def box10459_12_gram13 : Tree 12 := .split 17 0xb7957495b2955374823095a7a974327074957043a0547054534095a754974297a974 3 4 (74642141527486) box10459_12_gram14 box10459_12_gram15
private theorem box10459_12_gram13_checked : box10459_12_gram13.checkToFrom row10459Orientation.signs (fun _ => false) box10459_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box10459_12_gram13_run box10459_12_gram13_left_eq box10459_12_gram13_right_eq box10459_12_gram14_checked box10459_12_gram15_checked

def box10459_12_gram3 : Tree 12 := .split 3 0x438040314380 4 7 (-82507216272715) box10459_12_gram4 box10459_12_gram13
private theorem box10459_12_gram3_checked : box10459_12_gram3.checkToFrom row10459Orientation.signs (fun _ => false) box10459_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box10459_12_gram3_run box10459_12_gram3_left_eq box10459_12_gram3_right_eq box10459_12_gram4_checked box10459_12_gram13_checked

private def box10459_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_12_gram2_right.bind (run row10459Orientation.signs 32 0x4280824082bab2a882b5b2a3a2434231a84085408240213043105497a04380435043a04274328231423140313240823021304310539793a48143423140313240431042104031431042a340314310))).map Grid.toRows)
private def box10459_12_gram16_run0 : Option (Grid 12) := box10459_12_gram16_run0Rows.map Grid.ofRows
private theorem box10459_12_gram16_run0_eq : (box10459_12_gram2_right.bind (run row10459Orientation.signs 32 0x4280824082bab2a882b5b2a3a2434231a84085408240213043105497a04380435043a04274328231423140313240823021304310539793a48143423140313240431042104031431042a340314310)) = box10459_12_gram16_run0 := by decide +kernel

private def box10459_12_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_12_gram16_run0.bind (run row10459Orientation.signs 7 0x4280824082bab2a882b5b2a3a243))).map Grid.toRows)
private def box10459_12_gram16_run32 : Option (Grid 12) := box10459_12_gram16_run32Rows.map Grid.ofRows
private theorem box10459_12_gram16_run32_eq : (box10459_12_gram16_run0.bind (run row10459Orientation.signs 7 0x4280824082bab2a882b5b2a3a243)) = box10459_12_gram16_run32 := by decide +kernel

private theorem box10459_12_gram16_run : box10459_12_gram2_right.bind (run row10459Orientation.signs 39 0x4280824082bab2a882b5b2a3a2434231a84085408240213043105497a04380435043a04274328231423140313240823021304310539793a48143423140313240431042104031431042a340314310) = box10459_12_gram16_run32 :=
  run_from_eq row10459Orientation.signs 32 7 0x4280824082bab2a882b5b2a3a2434231a84085408240213043105497a04380435043a04274328231423140313240823021304310539793a48143423140313240431042104031431042a340314310 box10459_12_gram16_run0_eq (box10459_12_gram16_run32_eq)

def box10459_12_gram16 : Tree 12 := .close 39 0x4280824082bab2a882b5b2a3a2434231a84085408240213043105497a04380435043a04274328231423140313240823021304310539793a48143423140313240431042104031431042a340314310
private theorem box10459_12_gram16_checked : box10459_12_gram16.checkToFrom row10459Orientation.signs (fun _ => false) box10459_12_gram2_right = true :=
  Tree.checkToFrom_close_eq box10459_12_gram16_run (by decide +kernel)

def box10459_12_gram2 : Tree 12 := .split 4 0x4031438040314380 3 4 (98204838982913) box10459_12_gram3 box10459_12_gram16
private theorem box10459_12_gram2_checked : box10459_12_gram2.checkToFrom row10459Orientation.signs (fun _ => false) box10459_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box10459_12_gram2_run box10459_12_gram2_left_eq box10459_12_gram2_right_eq box10459_12_gram3_checked box10459_12_gram16_checked

def box10459_12_gram0 : Tree 12 := .split 4 0x2130b3a8a0833270 4 7 (-119846913165763) box10459_12_gram1 box10459_12_gram2
private theorem box10459_12_gram0_checked : box10459_12_gram0.checkToFrom row10459Orientation.signs (fun _ => false) box10459_12_start = true :=
  Tree.checkToFrom_split_eq box10459_12_gram0_run box10459_12_gram0_left_eq box10459_12_gram0_right_eq box10459_12_gram1_checked box10459_12_gram2_checked

def box10459_12 : CoherenceTree 12 := .box box10459_12_gram0

theorem box10459_12_checked : box10459_12.withAngles row10459Pattern row10459Orientation.signs row10459Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10459Pattern) (s := row10459Orientation.signs) (cuts := row10459Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box10459_12_gram0)
    box10459_12_start_eq box10459_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
