module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23926 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23926_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23926Pattern row23926Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box23926_7_start : Option (Grid 12) := box23926_7_startRows.map Grid.ofRows
private theorem box23926_7_start_eq : (some (angleStart row23926Pattern row23926Cuts (207112806300908, 207482242207841))) = box23926_7_start := by decide +kernel

private def box23926_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_7_start.bind (run row23926Orientation.signs 17 0x50212160213032106052502121303210213032102130321042b6b062216021303210))).map Grid.toRows)
private def box23926_7_gram0_run0 : Option (Grid 12) := box23926_7_gram0_run0Rows.map Grid.ofRows
private theorem box23926_7_gram0_run0_eq : (box23926_7_start.bind (run row23926Orientation.signs 17 0x50212160213032106052502121303210213032102130321042b6b062216021303210)) = box23926_7_gram0_run0 := by decide +kernel

private theorem box23926_7_gram0_run : box23926_7_start.bind (run row23926Orientation.signs 17 0x50212160213032106052502121303210213032102130321042b6b062216021303210) = box23926_7_gram0_run0 :=
  box23926_7_gram0_run0_eq

private def box23926_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_7_gram0_run0 0 0 0 5 (167815069062242) false).map Grid.toRows)
private def box23926_7_gram0_left : Option (Grid 12) := box23926_7_gram0_leftRows.map Grid.ofRows
private theorem box23926_7_gram0_left_eq : splitChild? row23926Orientation.signs box23926_7_gram0_run0 0 0 0 5 (167815069062242) false = box23926_7_gram0_left := by decide +kernel

private def box23926_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_7_gram0_run0 0 0 0 5 (167815069062242) true).map Grid.toRows)
private def box23926_7_gram0_right : Option (Grid 12) := box23926_7_gram0_rightRows.map Grid.ofRows
private theorem box23926_7_gram0_right_eq : splitChild? row23926Orientation.signs box23926_7_gram0_run0 0 0 0 5 (167815069062242) true = box23926_7_gram0_right := by decide +kernel

private def box23926_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_7_gram0_left.bind (run row23926Orientation.signs 32 0x8753854354b28472437273427532843282b14261325182315321432164b042b02160813021305320b120321074a973b894a7978597a480b398639853b3526352b1526152b0526052b732753286b186714061405186315421b32173215321502142b0956094602160213074205320b1207120631032107053b1526152b052605242614061502164b042b021602130612032107385b05260527032805150215460215021303210))).map Grid.toRows)
private def box23926_7_gram1_run0 : Option (Grid 12) := box23926_7_gram1_run0Rows.map Grid.ofRows
private theorem box23926_7_gram1_run0_eq : (box23926_7_gram0_left.bind (run row23926Orientation.signs 32 0x8753854354b28472437273427532843282b14261325182315321432164b042b02160813021305320b120321074a973b894a7978597a480b398639853b3526352b1526152b0526052b732753286b186714061405186315421b32173215321502142b0956094602160213074205320b1207120631032107053b1526152b052605242614061502164b042b021602130612032107385b05260527032805150215460215021303210)) = box23926_7_gram1_run0 := by decide +kernel

private def box23926_7_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_7_gram1_run0.bind (run row23926Orientation.signs 32 0x8753854354b28472437273427532843282b14261325182315321432164b042b02160813021305320b120321074a973b894a7978597a480b398639853b3526352b1526152b0526052b732753286b186714061405186315421b32173215321502142b095609460))).map Grid.toRows)
private def box23926_7_gram1_run32 : Option (Grid 12) := box23926_7_gram1_run32Rows.map Grid.ofRows
private theorem box23926_7_gram1_run32_eq : (box23926_7_gram1_run0.bind (run row23926Orientation.signs 32 0x8753854354b28472437273427532843282b14261325182315321432164b042b02160813021305320b120321074a973b894a7978597a480b398639853b3526352b1526152b0526052b732753286b186714061405186315421b32173215321502142b095609460)) = box23926_7_gram1_run32 := by decide +kernel

private def box23926_7_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_7_gram1_run32.bind (run row23926Orientation.signs 19 0x8753854354b28472437273427532843282b14261325182315321432164b042b0216081302130))).map Grid.toRows)
private def box23926_7_gram1_run64 : Option (Grid 12) := box23926_7_gram1_run64Rows.map Grid.ofRows
private theorem box23926_7_gram1_run64_eq : (box23926_7_gram1_run32.bind (run row23926Orientation.signs 19 0x8753854354b28472437273427532843282b14261325182315321432164b042b0216081302130)) = box23926_7_gram1_run64 := by decide +kernel

private theorem box23926_7_gram1_run : box23926_7_gram0_left.bind (run row23926Orientation.signs 83 0x8753854354b28472437273427532843282b14261325182315321432164b042b02160813021305320b120321074a973b894a7978597a480b398639853b3526352b1526152b0526052b732753286b186714061405186315421b32173215321502142b0956094602160213074205320b1207120631032107053b1526152b052605242614061502164b042b021602130612032107385b05260527032805150215460215021303210) = box23926_7_gram1_run64 :=
  run_from_eq row23926Orientation.signs 32 51 0x8753854354b28472437273427532843282b14261325182315321432164b042b02160813021305320b120321074a973b894a7978597a480b398639853b3526352b1526152b0526052b732753286b186714061405186315421b32173215321502142b0956094602160213074205320b1207120631032107053b1526152b052605242614061502164b042b021602130612032107385b05260527032805150215460215021303210 box23926_7_gram1_run0_eq (run_from_eq row23926Orientation.signs 32 19 0x8753854354b28472437273427532843282b14261325182315321432164b042b02160813021305320b120321074a973b894a7978597a480b398639853b3526352b1526152b0526052b732753286b186714061405186315421b32173215321502142b095609460 box23926_7_gram1_run32_eq (box23926_7_gram1_run64_eq))

def box23926_7_gram1 : Tree 12 := .close 83 0x8753854354b28472437273427532843282b14261325182315321432164b042b02160813021305320b120321074a973b894a7978597a480b398639853b3526352b1526152b0526052b732753286b186714061405186315421b32173215321502142b0956094602160213074205320b1207120631032107053b1526152b052605242614061502164b042b021602130612032107385b05260527032805150215460215021303210
private theorem box23926_7_gram1_checked : box23926_7_gram1.checkToFrom row23926Orientation.signs (fun _ => false) box23926_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box23926_7_gram1_run (by decide +kernel)

private def box23926_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_7_gram0_right.bind (run row23926Orientation.signs 4 0x2130321021606052))).map Grid.toRows)
private def box23926_7_gram2_run0 : Option (Grid 12) := box23926_7_gram2_run0Rows.map Grid.ofRows
private theorem box23926_7_gram2_run0_eq : (box23926_7_gram0_right.bind (run row23926Orientation.signs 4 0x2130321021606052)) = box23926_7_gram2_run0 := by decide +kernel

private theorem box23926_7_gram2_run : box23926_7_gram0_right.bind (run row23926Orientation.signs 4 0x2130321021606052) = box23926_7_gram2_run0 :=
  box23926_7_gram2_run0_eq

private def box23926_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_7_gram2_run0 0 0 0 5 (187648655635041) false).map Grid.toRows)
private def box23926_7_gram2_left : Option (Grid 12) := box23926_7_gram2_leftRows.map Grid.ofRows
private theorem box23926_7_gram2_left_eq : splitChild? row23926Orientation.signs box23926_7_gram2_run0 0 0 0 5 (187648655635041) false = box23926_7_gram2_left := by decide +kernel

private def box23926_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_7_gram2_run0 0 0 0 5 (187648655635041) true).map Grid.toRows)
private def box23926_7_gram2_right : Option (Grid 12) := box23926_7_gram2_rightRows.map Grid.ofRows
private theorem box23926_7_gram2_right_eq : splitChild? row23926Orientation.signs box23926_7_gram2_run0 0 0 0 5 (187648655635041) true = box23926_7_gram2_right := by decide +kernel

private def box23926_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_7_gram2_left.bind (run row23926Orientation.signs 32 0x74a973b894a797a49753b7327532406164b042b0742074a973b894a797a49753b352b73275324061321074a973b861b597a49753b352b152b7327532946021307420321074a973b897a49753b7327532406164b042b094602130742073b8b352b7327032406164b042b0321073b861b5b352b152b732406164b02130321073b861b576b2b352b152b732406164b02130321073b861b5b352b152b732406164b02130321073b861b5b352b152b732406121303210b3526152213032102160213032107385b052605221505310))).map Grid.toRows)
private def box23926_7_gram3_run0 : Option (Grid 12) := box23926_7_gram3_run0Rows.map Grid.ofRows
private theorem box23926_7_gram3_run0_eq : (box23926_7_gram2_left.bind (run row23926Orientation.signs 32 0x74a973b894a797a49753b7327532406164b042b0742074a973b894a797a49753b352b73275324061321074a973b861b597a49753b352b152b7327532946021307420321074a973b897a49753b7327532406164b042b094602130742073b8b352b7327032406164b042b0321073b861b5b352b152b732406164b02130321073b861b576b2b352b152b732406164b02130321073b861b5b352b152b732406164b02130321073b861b5b352b152b732406121303210b3526152213032102160213032107385b052605221505310)) = box23926_7_gram3_run0 := by decide +kernel

private def box23926_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_7_gram3_run0.bind (run row23926Orientation.signs 32 0x74a973b894a797a49753b7327532406164b042b0742074a973b894a797a49753b352b73275324061321074a973b861b597a49753b352b152b7327532946021307420321074a973b897a49753b7327532406164b042b094602130742073b8b352b7327032406164b042b0321073b861b5b352b152b732406164b02130321073b861b576b2b352b152b7324061))).map Grid.toRows)
private def box23926_7_gram3_run32 : Option (Grid 12) := box23926_7_gram3_run32Rows.map Grid.ofRows
private theorem box23926_7_gram3_run32_eq : (box23926_7_gram3_run0.bind (run row23926Orientation.signs 32 0x74a973b894a797a49753b7327532406164b042b0742074a973b894a797a49753b352b73275324061321074a973b861b597a49753b352b152b7327532946021307420321074a973b897a49753b7327532406164b042b094602130742073b8b352b7327032406164b042b0321073b861b5b352b152b732406164b02130321073b861b576b2b352b152b7324061)) = box23926_7_gram3_run32 := by decide +kernel

private def box23926_7_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_7_gram3_run32.bind (run row23926Orientation.signs 32 0x74a973b894a797a49753b7327532406164b042b0742074a973b894a797a49753b352b73275324061321074a973b861b597a49753b352b152b7327532946021307420321074a973b897a49753))).map Grid.toRows)
private def box23926_7_gram3_run64 : Option (Grid 12) := box23926_7_gram3_run64Rows.map Grid.ofRows
private theorem box23926_7_gram3_run64_eq : (box23926_7_gram3_run32.bind (run row23926Orientation.signs 32 0x74a973b894a797a49753b7327532406164b042b0742074a973b894a797a49753b352b73275324061321074a973b861b597a49753b352b152b7327532946021307420321074a973b897a49753)) = box23926_7_gram3_run64 := by decide +kernel

private def box23926_7_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_7_gram3_run64.bind (run row23926Orientation.signs 6 0x74a973b894a797a49753b732))).map Grid.toRows)
private def box23926_7_gram3_run96 : Option (Grid 12) := box23926_7_gram3_run96Rows.map Grid.ofRows
private theorem box23926_7_gram3_run96_eq : (box23926_7_gram3_run64.bind (run row23926Orientation.signs 6 0x74a973b894a797a49753b732)) = box23926_7_gram3_run96 := by decide +kernel

private theorem box23926_7_gram3_run : box23926_7_gram2_left.bind (run row23926Orientation.signs 102 0x74a973b894a797a49753b7327532406164b042b0742074a973b894a797a49753b352b73275324061321074a973b861b597a49753b352b152b7327532946021307420321074a973b897a49753b7327532406164b042b094602130742073b8b352b7327032406164b042b0321073b861b5b352b152b732406164b02130321073b861b576b2b352b152b732406164b02130321073b861b5b352b152b732406164b02130321073b861b5b352b152b732406121303210b3526152213032102160213032107385b052605221505310) = box23926_7_gram3_run96 :=
  run_from_eq row23926Orientation.signs 32 70 0x74a973b894a797a49753b7327532406164b042b0742074a973b894a797a49753b352b73275324061321074a973b861b597a49753b352b152b7327532946021307420321074a973b897a49753b7327532406164b042b094602130742073b8b352b7327032406164b042b0321073b861b5b352b152b732406164b02130321073b861b576b2b352b152b732406164b02130321073b861b5b352b152b732406164b02130321073b861b5b352b152b732406121303210b3526152213032102160213032107385b052605221505310 box23926_7_gram3_run0_eq (run_from_eq row23926Orientation.signs 32 38 0x74a973b894a797a49753b7327532406164b042b0742074a973b894a797a49753b352b73275324061321074a973b861b597a49753b352b152b7327532946021307420321074a973b897a49753b7327532406164b042b094602130742073b8b352b7327032406164b042b0321073b861b5b352b152b732406164b02130321073b861b576b2b352b152b7324061 box23926_7_gram3_run32_eq (run_from_eq row23926Orientation.signs 32 6 0x74a973b894a797a49753b7327532406164b042b0742074a973b894a797a49753b352b73275324061321074a973b861b597a49753b352b152b7327532946021307420321074a973b897a49753 box23926_7_gram3_run64_eq (box23926_7_gram3_run96_eq)))

private def box23926_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_7_gram3_run96 0 0 0 5 (177731862348641) false).map Grid.toRows)
private def box23926_7_gram3_left : Option (Grid 12) := box23926_7_gram3_leftRows.map Grid.ofRows
private theorem box23926_7_gram3_left_eq : splitChild? row23926Orientation.signs box23926_7_gram3_run96 0 0 0 5 (177731862348641) false = box23926_7_gram3_left := by decide +kernel

private def box23926_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_7_gram3_run96 0 0 0 5 (177731862348641) true).map Grid.toRows)
private def box23926_7_gram3_right : Option (Grid 12) := box23926_7_gram3_rightRows.map Grid.ofRows
private theorem box23926_7_gram3_right_eq : splitChild? row23926Orientation.signs box23926_7_gram3_run96 0 0 0 5 (177731862348641) true = box23926_7_gram3_right := by decide +kernel

private def box23926_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_7_gram3_left.bind (run row23926Orientation.signs 29 0x20744273437273427042743270324061432164b042b0216061502130321074a973b894a797a49753b352b0526052b73275329460215074205310))).map Grid.toRows)
private def box23926_7_gram4_run0 : Option (Grid 12) := box23926_7_gram4_run0Rows.map Grid.ofRows
private theorem box23926_7_gram4_run0_eq : (box23926_7_gram3_left.bind (run row23926Orientation.signs 29 0x20744273437273427042743270324061432164b042b0216061502130321074a973b894a797a49753b352b0526052b73275329460215074205310)) = box23926_7_gram4_run0 := by decide +kernel

private theorem box23926_7_gram4_run : box23926_7_gram3_left.bind (run row23926Orientation.signs 29 0x20744273437273427042743270324061432164b042b0216061502130321074a973b894a797a49753b352b0526052b73275329460215074205310) = box23926_7_gram4_run0 :=
  box23926_7_gram4_run0_eq

def box23926_7_gram4 : Tree 12 := .close 29 0x20744273437273427042743270324061432164b042b0216061502130321074a973b894a797a49753b352b0526052b73275329460215074205310
private theorem box23926_7_gram4_checked : box23926_7_gram4.checkToFrom row23926Orientation.signs (fun _ => false) box23926_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box23926_7_gram4_run (by decide +kernel)

private def box23926_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_7_gram3_right.bind (run row23926Orientation.signs 15 0x6397739697a4764294b0b96074a973b894a797a49753b3526352b0525310))).map Grid.toRows)
private def box23926_7_gram5_run0 : Option (Grid 12) := box23926_7_gram5_run0Rows.map Grid.ofRows
private theorem box23926_7_gram5_run0_eq : (box23926_7_gram3_right.bind (run row23926Orientation.signs 15 0x6397739697a4764294b0b96074a973b894a797a49753b3526352b0525310)) = box23926_7_gram5_run0 := by decide +kernel

private theorem box23926_7_gram5_run : box23926_7_gram3_right.bind (run row23926Orientation.signs 15 0x6397739697a4764294b0b96074a973b894a797a49753b3526352b0525310) = box23926_7_gram5_run0 :=
  box23926_7_gram5_run0_eq

def box23926_7_gram5 : Tree 12 := .close 15 0x6397739697a4764294b0b96074a973b894a797a49753b3526352b0525310
private theorem box23926_7_gram5_checked : box23926_7_gram5.checkToFrom row23926Orientation.signs (fun _ => false) box23926_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box23926_7_gram5_run (by decide +kernel)

def box23926_7_gram3 : Tree 12 := .split 102 0x74a973b894a797a49753b7327532406164b042b0742074a973b894a797a49753b352b73275324061321074a973b861b597a49753b352b152b7327532946021307420321074a973b897a49753b7327532406164b042b094602130742073b8b352b7327032406164b042b0321073b861b5b352b152b732406164b02130321073b861b576b2b352b152b732406164b02130321073b861b5b352b152b732406164b02130321073b861b5b352b152b732406121303210b3526152213032102160213032107385b052605221505310 0 5 (177731862348641) box23926_7_gram4 box23926_7_gram5
private theorem box23926_7_gram3_checked : box23926_7_gram3.checkToFrom row23926Orientation.signs (fun _ => false) box23926_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box23926_7_gram3_run box23926_7_gram3_left_eq box23926_7_gram3_right_eq box23926_7_gram4_checked box23926_7_gram5_checked

private def box23926_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_7_gram2_right.bind (run row23926Orientation.signs 16 0x406164b054b2406164b042b061b5b152406164b05460b1602160b05260522150))).map Grid.toRows)
private def box23926_7_gram6_run0 : Option (Grid 12) := box23926_7_gram6_run0Rows.map Grid.ofRows
private theorem box23926_7_gram6_run0_eq : (box23926_7_gram2_right.bind (run row23926Orientation.signs 16 0x406164b054b2406164b042b061b5b152406164b05460b1602160b05260522150)) = box23926_7_gram6_run0 := by decide +kernel

private theorem box23926_7_gram6_run : box23926_7_gram2_right.bind (run row23926Orientation.signs 16 0x406164b054b2406164b042b061b5b152406164b05460b1602160b05260522150) = box23926_7_gram6_run0 :=
  box23926_7_gram6_run0_eq

private def box23926_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_7_gram6_run0 0 0 0 5 (197565448921441) false).map Grid.toRows)
private def box23926_7_gram6_left : Option (Grid 12) := box23926_7_gram6_leftRows.map Grid.ofRows
private theorem box23926_7_gram6_left_eq : splitChild? row23926Orientation.signs box23926_7_gram6_run0 0 0 0 5 (197565448921441) false = box23926_7_gram6_left := by decide +kernel

private def box23926_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_7_gram6_run0 0 0 0 5 (197565448921441) true).map Grid.toRows)
private def box23926_7_gram6_right : Option (Grid 12) := box23926_7_gram6_rightRows.map Grid.ofRows
private theorem box23926_7_gram6_right_eq : splitChild? row23926Orientation.signs box23926_7_gram6_run0 0 0 0 5 (197565448921441) true = box23926_7_gram6_right := by decide +kernel

private def box23926_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_7_gram6_left.bind (run row23926Orientation.signs 32 0xa064a693a372a072a2b0ba40a640a3b9a0b973b8a0b2b732ba4073b8a094a0b2a072b732406164b0a243b35243614061435194b06310321061b5a39454b2b152703243614061432194b064b042b0b960b16021606310321061b57385b152b052605221505310))).map Grid.toRows)
private def box23926_7_gram7_run0 : Option (Grid 12) := box23926_7_gram7_run0Rows.map Grid.ofRows
private theorem box23926_7_gram7_run0_eq : (box23926_7_gram6_left.bind (run row23926Orientation.signs 32 0xa064a693a372a072a2b0ba40a640a3b9a0b973b8a0b2b732ba4073b8a094a0b2a072b732406164b0a243b35243614061435194b06310321061b5a39454b2b152703243614061432194b064b042b0b960b16021606310321061b57385b152b052605221505310)) = box23926_7_gram7_run0 := by decide +kernel

private def box23926_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_7_gram7_run0.bind (run row23926Orientation.signs 19 0xa064a693a372a072a2b0ba40a640a3b9a0b973b8a0b2b732ba4073b8a094a0b2a072b7324061))).map Grid.toRows)
private def box23926_7_gram7_run32 : Option (Grid 12) := box23926_7_gram7_run32Rows.map Grid.ofRows
private theorem box23926_7_gram7_run32_eq : (box23926_7_gram7_run0.bind (run row23926Orientation.signs 19 0xa064a693a372a072a2b0ba40a640a3b9a0b973b8a0b2b732ba4073b8a094a0b2a072b7324061)) = box23926_7_gram7_run32 := by decide +kernel

private theorem box23926_7_gram7_run : box23926_7_gram6_left.bind (run row23926Orientation.signs 51 0xa064a693a372a072a2b0ba40a640a3b9a0b973b8a0b2b732ba4073b8a094a0b2a072b732406164b0a243b35243614061435194b06310321061b5a39454b2b152703243614061432194b064b042b0b960b16021606310321061b57385b152b052605221505310) = box23926_7_gram7_run32 :=
  run_from_eq row23926Orientation.signs 32 19 0xa064a693a372a072a2b0ba40a640a3b9a0b973b8a0b2b732ba4073b8a094a0b2a072b732406164b0a243b35243614061435194b06310321061b5a39454b2b152703243614061432194b064b042b0b960b16021606310321061b57385b152b052605221505310 box23926_7_gram7_run0_eq (box23926_7_gram7_run32_eq)

def box23926_7_gram7 : Tree 12 := .close 51 0xa064a693a372a072a2b0ba40a640a3b9a0b973b8a0b2b732ba4073b8a094a0b2a072b732406164b0a243b35243614061435194b06310321061b5a39454b2b152703243614061432194b064b042b0b960b16021606310321061b57385b152b052605221505310
private theorem box23926_7_gram7_checked : box23926_7_gram7.checkToFrom row23926Orientation.signs (fun _ => false) box23926_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box23926_7_gram7_run (by decide +kernel)

private def box23926_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_7_gram6_right.bind (run row23926Orientation.signs 32 0xa064a693a3b2a0b2ba40a3b9a0b9a0b2ba40a094a643a043a072b352a34270424061435164b042b0a395a394a543a24354b2a34270324061435164b042b074206310321061b521b5a5b4a394ba64a24354b2a372b15270324361406194b064b042b0b960b16021606310321061b57385b152b0526052435121505310))).map Grid.toRows)
private def box23926_7_gram8_run0 : Option (Grid 12) := box23926_7_gram8_run0Rows.map Grid.ofRows
private theorem box23926_7_gram8_run0_eq : (box23926_7_gram6_right.bind (run row23926Orientation.signs 32 0xa064a693a3b2a0b2ba40a3b9a0b9a0b2ba40a094a643a043a072b352a34270424061435164b042b0a395a394a543a24354b2a34270324061435164b042b074206310321061b521b5a5b4a394ba64a24354b2a372b15270324361406194b064b042b0b960b16021606310321061b57385b152b0526052435121505310)) = box23926_7_gram8_run0 := by decide +kernel

private def box23926_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_7_gram8_run0.bind (run row23926Orientation.signs 30 0xa064a693a3b2a0b2ba40a3b9a0b9a0b2ba40a094a643a043a072b352a34270424061435164b042b0a395a394a543a24354b2a34270324061435164b0))).map Grid.toRows)
private def box23926_7_gram8_run32 : Option (Grid 12) := box23926_7_gram8_run32Rows.map Grid.ofRows
private theorem box23926_7_gram8_run32_eq : (box23926_7_gram8_run0.bind (run row23926Orientation.signs 30 0xa064a693a3b2a0b2ba40a3b9a0b9a0b2ba40a094a643a043a072b352a34270424061435164b042b0a395a394a543a24354b2a34270324061435164b0)) = box23926_7_gram8_run32 := by decide +kernel

private theorem box23926_7_gram8_run : box23926_7_gram6_right.bind (run row23926Orientation.signs 62 0xa064a693a3b2a0b2ba40a3b9a0b9a0b2ba40a094a643a043a072b352a34270424061435164b042b0a395a394a543a24354b2a34270324061435164b042b074206310321061b521b5a5b4a394ba64a24354b2a372b15270324361406194b064b042b0b960b16021606310321061b57385b152b0526052435121505310) = box23926_7_gram8_run32 :=
  run_from_eq row23926Orientation.signs 32 30 0xa064a693a3b2a0b2ba40a3b9a0b9a0b2ba40a094a643a043a072b352a34270424061435164b042b0a395a394a543a24354b2a34270324061435164b042b074206310321061b521b5a5b4a394ba64a24354b2a372b15270324361406194b064b042b0b960b16021606310321061b57385b152b0526052435121505310 box23926_7_gram8_run0_eq (box23926_7_gram8_run32_eq)

def box23926_7_gram8 : Tree 12 := .close 62 0xa064a693a3b2a0b2ba40a3b9a0b9a0b2ba40a094a643a043a072b352a34270424061435164b042b0a395a394a543a24354b2a34270324061435164b042b074206310321061b521b5a5b4a394ba64a24354b2a372b15270324361406194b064b042b0b960b16021606310321061b57385b152b0526052435121505310
private theorem box23926_7_gram8_checked : box23926_7_gram8.checkToFrom row23926Orientation.signs (fun _ => false) box23926_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box23926_7_gram8_run (by decide +kernel)

def box23926_7_gram6 : Tree 12 := .split 16 0x406164b054b2406164b042b061b5b152406164b05460b1602160b05260522150 0 5 (197565448921441) box23926_7_gram7 box23926_7_gram8
private theorem box23926_7_gram6_checked : box23926_7_gram6.checkToFrom row23926Orientation.signs (fun _ => false) box23926_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box23926_7_gram6_run box23926_7_gram6_left_eq box23926_7_gram6_right_eq box23926_7_gram7_checked box23926_7_gram8_checked

def box23926_7_gram2 : Tree 12 := .split 4 0x2130321021606052 0 5 (187648655635041) box23926_7_gram3 box23926_7_gram6
private theorem box23926_7_gram2_checked : box23926_7_gram2.checkToFrom row23926Orientation.signs (fun _ => false) box23926_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box23926_7_gram2_run box23926_7_gram2_left_eq box23926_7_gram2_right_eq box23926_7_gram3_checked box23926_7_gram6_checked

def box23926_7_gram0 : Tree 12 := .split 17 0x50212160213032106052502121303210213032102130321042b6b062216021303210 0 5 (167815069062242) box23926_7_gram1 box23926_7_gram2
private theorem box23926_7_gram0_checked : box23926_7_gram0.checkToFrom row23926Orientation.signs (fun _ => false) box23926_7_start = true :=
  Tree.checkToFrom_split_eq box23926_7_gram0_run box23926_7_gram0_left_eq box23926_7_gram0_right_eq box23926_7_gram1_checked box23926_7_gram2_checked

def box23926_7 : CoherenceTree 12 := .box box23926_7_gram0

theorem box23926_7_checked : box23926_7.withAngles row23926Pattern row23926Orientation.signs row23926Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23926Pattern) (s := row23926Orientation.signs) (cuts := row23926Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box23926_7_gram0)
    box23926_7_start_eq box23926_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
