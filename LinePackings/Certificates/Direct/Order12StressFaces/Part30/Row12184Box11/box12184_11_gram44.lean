module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box11.Bounds

/-! # Gram checks for row 12184 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12184_11_gram44_run : box12184_11_gram43_left.bind (run row12184Orientation.signs 0 0x0) = box12184_11_gram43_left :=
  run_from_zero row12184Orientation.signs 0 box12184_11_gram43_left

private def box12184_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram43_left 0 0 0 5 (139699185165478) false).map Grid.toRows)
private def box12184_11_gram44_left : Option (Grid 12) := box12184_11_gram44_leftRows.map Grid.ofRows
private theorem box12184_11_gram44_left_eq : splitChild? row12184Orientation.signs box12184_11_gram43_left 0 0 0 5 (139699185165478) false = box12184_11_gram44_left := by decide +kernel

private def box12184_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram43_left 0 0 0 5 (139699185165478) true).map Grid.toRows)
private def box12184_11_gram44_right : Option (Grid 12) := box12184_11_gram44_rightRows.map Grid.ofRows
private theorem box12184_11_gram44_right_eq : splitChild? row12184Orientation.signs box12184_11_gram43_left 0 0 0 5 (139699185165478) true = box12184_11_gram44_right := by decide +kernel

private def box12184_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram44_left.bind (run row12184Orientation.signs 4 0x5310512021707250))).map Grid.toRows)
private def box12184_11_gram45_run0 : Option (Grid 12) := box12184_11_gram45_run0Rows.map Grid.ofRows
private theorem box12184_11_gram45_run0_eq : (box12184_11_gram44_left.bind (run row12184Orientation.signs 4 0x5310512021707250)) = box12184_11_gram45_run0 := by decide +kernel

private theorem box12184_11_gram45_run : box12184_11_gram44_left.bind (run row12184Orientation.signs 4 0x5310512021707250) = box12184_11_gram45_run0 :=
  box12184_11_gram45_run0_eq

private def box12184_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram45_run0 0 0 0 7 (141247229609602) false).map Grid.toRows)
private def box12184_11_gram45_left : Option (Grid 12) := box12184_11_gram45_leftRows.map Grid.ofRows
private theorem box12184_11_gram45_left_eq : splitChild? row12184Orientation.signs box12184_11_gram45_run0 0 0 0 7 (141247229609602) false = box12184_11_gram45_left := by decide +kernel

private def box12184_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram45_run0 0 0 0 7 (141247229609602) true).map Grid.toRows)
private def box12184_11_gram45_right : Option (Grid 12) := box12184_11_gram45_rightRows.map Grid.ofRows
private theorem box12184_11_gram45_right_eq : splitChild? row12184Orientation.signs box12184_11_gram45_run0 0 0 0 7 (141247229609602) true = box12184_11_gram45_right := by decide +kernel

private def box12184_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram45_left.bind (run row12184Orientation.signs 2 0x70535370))).map Grid.toRows)
private def box12184_11_gram46_run0 : Option (Grid 12) := box12184_11_gram46_run0Rows.map Grid.ofRows
private theorem box12184_11_gram46_run0_eq : (box12184_11_gram45_left.bind (run row12184Orientation.signs 2 0x70535370)) = box12184_11_gram46_run0 := by decide +kernel

private theorem box12184_11_gram46_run : box12184_11_gram45_left.bind (run row12184Orientation.signs 2 0x70535370) = box12184_11_gram46_run0 :=
  box12184_11_gram46_run0_eq

def box12184_11_gram46 : Tree 12 := .close 2 0x70535370
private theorem box12184_11_gram46_checked : box12184_11_gram46.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram45_left = true :=
  Tree.checkToFrom_close_eq box12184_11_gram46_run (by decide +kernel)

private def box12184_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram45_right.bind (run row12184Orientation.signs 2 0x70535370))).map Grid.toRows)
private def box12184_11_gram47_run0 : Option (Grid 12) := box12184_11_gram47_run0Rows.map Grid.ofRows
private theorem box12184_11_gram47_run0_eq : (box12184_11_gram45_right.bind (run row12184Orientation.signs 2 0x70535370)) = box12184_11_gram47_run0 := by decide +kernel

private theorem box12184_11_gram47_run : box12184_11_gram45_right.bind (run row12184Orientation.signs 2 0x70535370) = box12184_11_gram47_run0 :=
  box12184_11_gram47_run0_eq

def box12184_11_gram47 : Tree 12 := .close 2 0x70535370
private theorem box12184_11_gram47_checked : box12184_11_gram47.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box12184_11_gram47_run (by decide +kernel)

def box12184_11_gram45 : Tree 12 := .split 4 0x5310512021707250 0 7 (141247229609602) box12184_11_gram46 box12184_11_gram47
private theorem box12184_11_gram45_checked : box12184_11_gram45.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram44_left = true :=
  Tree.checkToFrom_split_eq box12184_11_gram45_run box12184_11_gram45_left_eq box12184_11_gram45_right_eq box12184_11_gram46_checked box12184_11_gram47_checked

private def box12184_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram44_right.bind (run row12184Orientation.signs 6 0x5310b0a5a075a05260525120))).map Grid.toRows)
private def box12184_11_gram48_run0 : Option (Grid 12) := box12184_11_gram48_run0Rows.map Grid.ofRows
private theorem box12184_11_gram48_run0_eq : (box12184_11_gram44_right.bind (run row12184Orientation.signs 6 0x5310b0a5a075a05260525120)) = box12184_11_gram48_run0 := by decide +kernel

private theorem box12184_11_gram48_run : box12184_11_gram44_right.bind (run row12184Orientation.signs 6 0x5310b0a5a075a05260525120) = box12184_11_gram48_run0 :=
  box12184_11_gram48_run0_eq

private def box12184_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram48_run0 0 0 0 7 (141247229609602) false).map Grid.toRows)
private def box12184_11_gram48_left : Option (Grid 12) := box12184_11_gram48_leftRows.map Grid.ofRows
private theorem box12184_11_gram48_left_eq : splitChild? row12184Orientation.signs box12184_11_gram48_run0 0 0 0 7 (141247229609602) false = box12184_11_gram48_left := by decide +kernel

private def box12184_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram48_run0 0 0 0 7 (141247229609602) true).map Grid.toRows)
private def box12184_11_gram48_right : Option (Grid 12) := box12184_11_gram48_rightRows.map Grid.ofRows
private theorem box12184_11_gram48_right_eq : splitChild? row12184Orientation.signs box12184_11_gram48_run0 0 0 0 7 (141247229609602) true = box12184_11_gram48_right := by decide +kernel

private def box12184_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram48_left.bind (run row12184Orientation.signs 32 0x617561a45164615454a3a653a6436172653272614351725132a032705170725021507130513053106498a3b7a1b751b78496a675b3756375a07561b4869454a3b183507370536532435186b084b064b061b032a0327051707130531051b78496b375a3756375b075a07560b454a3b183b0738073507370536072653240b14351725187b086b064b054a032a06370327051702170a2507130531086b951b7b986b3756375b175b075a07560b4b183b0738073507370536072653240b17251325187b086b064b032a0637021707250531086b951b7b986b3756375b175b075a0756075b1838173b07380735073605251327251403187b086b032a0537051702170a2507250512053b7b3a7b3a5a375b075a0755073437153707130))).map Grid.toRows)
private def box12184_11_gram49_run0 : Option (Grid 12) := box12184_11_gram49_run0Rows.map Grid.ofRows
private theorem box12184_11_gram49_run0_eq : (box12184_11_gram48_left.bind (run row12184Orientation.signs 32 0x617561a45164615454a3a653a6436172653272614351725132a032705170725021507130513053106498a3b7a1b751b78496a675b3756375a07561b4869454a3b183507370536532435186b084b064b061b032a0327051707130531051b78496b375a3756375b075a07560b454a3b183b0738073507370536072653240b14351725187b086b064b054a032a06370327051702170a2507130531086b951b7b986b3756375b175b075a07560b4b183b0738073507370536072653240b17251325187b086b064b032a0637021707250531086b951b7b986b3756375b175b075a0756075b1838173b07380735073605251327251403187b086b032a0537051702170a2507250512053b7b3a7b3a5a375b075a0755073437153707130)) = box12184_11_gram49_run0 := by decide +kernel

private def box12184_11_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram49_run0.bind (run row12184Orientation.signs 32 0x617561a45164615454a3a653a6436172653272614351725132a032705170725021507130513053106498a3b7a1b751b78496a675b3756375a07561b4869454a3b183507370536532435186b084b064b061b032a0327051707130531051b78496b375a3756375b075a07560b454a3b183b0738073507370536072653240b14351725187b086b064b054a032a06370327051702170a2507130531086b951b7b986b3756375b175b075a07560b4b183b0738073507370536072653240b17251325187b086b064b032a0637021707250531086b951b7b986b3756375))).map Grid.toRows)
private def box12184_11_gram49_run32 : Option (Grid 12) := box12184_11_gram49_run32Rows.map Grid.ofRows
private theorem box12184_11_gram49_run32_eq : (box12184_11_gram49_run0.bind (run row12184Orientation.signs 32 0x617561a45164615454a3a653a6436172653272614351725132a032705170725021507130513053106498a3b7a1b751b78496a675b3756375a07561b4869454a3b183507370536532435186b084b064b061b032a0327051707130531051b78496b375a3756375b075a07560b454a3b183b0738073507370536072653240b14351725187b086b064b054a032a06370327051702170a2507130531086b951b7b986b3756375b175b075a07560b4b183b0738073507370536072653240b17251325187b086b064b032a0637021707250531086b951b7b986b3756375)) = box12184_11_gram49_run32 := by decide +kernel

private def box12184_11_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram49_run32.bind (run row12184Orientation.signs 32 0x617561a45164615454a3a653a6436172653272614351725132a032705170725021507130513053106498a3b7a1b751b78496a675b3756375a07561b4869454a3b183507370536532435186b084b064b061b032a0327051707130531051b78496b375a3756375b075a07560b454a3b183b0738073507370536072653240b14351725187b086b064b054a032a06370327051702170a25071305310))).map Grid.toRows)
private def box12184_11_gram49_run64 : Option (Grid 12) := box12184_11_gram49_run64Rows.map Grid.ofRows
private theorem box12184_11_gram49_run64_eq : (box12184_11_gram49_run32.bind (run row12184Orientation.signs 32 0x617561a45164615454a3a653a6436172653272614351725132a032705170725021507130513053106498a3b7a1b751b78496a675b3756375a07561b4869454a3b183507370536532435186b084b064b061b032a0327051707130531051b78496b375a3756375b075a07560b454a3b183b0738073507370536072653240b14351725187b086b064b054a032a06370327051702170a25071305310)) = box12184_11_gram49_run64 := by decide +kernel

private def box12184_11_gram49_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram49_run64.bind (run row12184Orientation.signs 32 0x617561a45164615454a3a653a6436172653272614351725132a032705170725021507130513053106498a3b7a1b751b78496a675b3756375a07561b4869454a3b183507370536532435186b084b064b061b032a0327051707130))).map Grid.toRows)
private def box12184_11_gram49_run96 : Option (Grid 12) := box12184_11_gram49_run96Rows.map Grid.ofRows
private theorem box12184_11_gram49_run96_eq : (box12184_11_gram49_run64.bind (run row12184Orientation.signs 32 0x617561a45164615454a3a653a6436172653272614351725132a032705170725021507130513053106498a3b7a1b751b78496a675b3756375a07561b4869454a3b183507370536532435186b084b064b061b032a0327051707130)) = box12184_11_gram49_run96 := by decide +kernel

private def box12184_11_gram49_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram49_run96.bind (run row12184Orientation.signs 13 0x617561a45164615454a3a653a6436172653272614351725132a0))).map Grid.toRows)
private def box12184_11_gram49_run128 : Option (Grid 12) := box12184_11_gram49_run128Rows.map Grid.ofRows
private theorem box12184_11_gram49_run128_eq : (box12184_11_gram49_run96.bind (run row12184Orientation.signs 13 0x617561a45164615454a3a653a6436172653272614351725132a0)) = box12184_11_gram49_run128 := by decide +kernel

private theorem box12184_11_gram49_run : box12184_11_gram48_left.bind (run row12184Orientation.signs 141 0x617561a45164615454a3a653a6436172653272614351725132a032705170725021507130513053106498a3b7a1b751b78496a675b3756375a07561b4869454a3b183507370536532435186b084b064b061b032a0327051707130531051b78496b375a3756375b075a07560b454a3b183b0738073507370536072653240b14351725187b086b064b054a032a06370327051702170a2507130531086b951b7b986b3756375b175b075a07560b4b183b0738073507370536072653240b17251325187b086b064b032a0637021707250531086b951b7b986b3756375b175b075a0756075b1838173b07380735073605251327251403187b086b032a0537051702170a2507250512053b7b3a7b3a5a375b075a0755073437153707130) = box12184_11_gram49_run128 :=
  run_from_eq row12184Orientation.signs 32 109 0x617561a45164615454a3a653a6436172653272614351725132a032705170725021507130513053106498a3b7a1b751b78496a675b3756375a07561b4869454a3b183507370536532435186b084b064b061b032a0327051707130531051b78496b375a3756375b075a07560b454a3b183b0738073507370536072653240b14351725187b086b064b054a032a06370327051702170a2507130531086b951b7b986b3756375b175b075a07560b4b183b0738073507370536072653240b17251325187b086b064b032a0637021707250531086b951b7b986b3756375b175b075a0756075b1838173b07380735073605251327251403187b086b032a0537051702170a2507250512053b7b3a7b3a5a375b075a0755073437153707130 box12184_11_gram49_run0_eq (run_from_eq row12184Orientation.signs 32 77 0x617561a45164615454a3a653a6436172653272614351725132a032705170725021507130513053106498a3b7a1b751b78496a675b3756375a07561b4869454a3b183507370536532435186b084b064b061b032a0327051707130531051b78496b375a3756375b075a07560b454a3b183b0738073507370536072653240b14351725187b086b064b054a032a06370327051702170a2507130531086b951b7b986b3756375b175b075a07560b4b183b0738073507370536072653240b17251325187b086b064b032a0637021707250531086b951b7b986b3756375 box12184_11_gram49_run32_eq (run_from_eq row12184Orientation.signs 32 45 0x617561a45164615454a3a653a6436172653272614351725132a032705170725021507130513053106498a3b7a1b751b78496a675b3756375a07561b4869454a3b183507370536532435186b084b064b061b032a0327051707130531051b78496b375a3756375b075a07560b454a3b183b0738073507370536072653240b14351725187b086b064b054a032a06370327051702170a25071305310 box12184_11_gram49_run64_eq (run_from_eq row12184Orientation.signs 32 13 0x617561a45164615454a3a653a6436172653272614351725132a032705170725021507130513053106498a3b7a1b751b78496a675b3756375a07561b4869454a3b183507370536532435186b084b064b061b032a0327051707130 box12184_11_gram49_run96_eq (box12184_11_gram49_run128_eq))))

def box12184_11_gram49 : Tree 12 := .close 141 0x617561a45164615454a3a653a6436172653272614351725132a032705170725021507130513053106498a3b7a1b751b78496a675b3756375a07561b4869454a3b183507370536532435186b084b064b061b032a0327051707130531051b78496b375a3756375b075a07560b454a3b183b0738073507370536072653240b14351725187b086b064b054a032a06370327051702170a2507130531086b951b7b986b3756375b175b075a07560b4b183b0738073507370536072653240b17251325187b086b064b032a0637021707250531086b951b7b986b3756375b175b075a0756075b1838173b07380735073605251327251403187b086b032a0537051702170a2507250512053b7b3a7b3a5a375b075a0755073437153707130
private theorem box12184_11_gram49_checked : box12184_11_gram49.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram48_left = true :=
  Tree.checkToFrom_close_eq box12184_11_gram49_run (by decide +kernel)

private def box12184_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram48_right.bind (run row12184Orientation.signs 7 0xb2a56370a250b0a5a07551707130))).map Grid.toRows)
private def box12184_11_gram50_run0 : Option (Grid 12) := box12184_11_gram50_run0Rows.map Grid.ofRows
private theorem box12184_11_gram50_run0_eq : (box12184_11_gram48_right.bind (run row12184Orientation.signs 7 0xb2a56370a250b0a5a07551707130)) = box12184_11_gram50_run0 := by decide +kernel

private theorem box12184_11_gram50_run : box12184_11_gram48_right.bind (run row12184Orientation.signs 7 0xb2a56370a250b0a5a07551707130) = box12184_11_gram50_run0 :=
  box12184_11_gram50_run0_eq

private def box12184_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram50_run0 0 0 0 5 (151119506641516) false).map Grid.toRows)
private def box12184_11_gram50_left : Option (Grid 12) := box12184_11_gram50_leftRows.map Grid.ofRows
private theorem box12184_11_gram50_left_eq : splitChild? row12184Orientation.signs box12184_11_gram50_run0 0 0 0 5 (151119506641516) false = box12184_11_gram50_left := by decide +kernel

private def box12184_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram50_run0 0 0 0 5 (151119506641516) true).map Grid.toRows)
private def box12184_11_gram50_right : Option (Grid 12) := box12184_11_gram50_rightRows.map Grid.ofRows
private theorem box12184_11_gram50_right_eq : splitChild? row12184Orientation.signs box12184_11_gram50_run0 0 0 0 5 (151119506641516) true = box12184_11_gram50_right := by decide +kernel

private def box12184_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram50_left.bind (run row12184Orientation.signs 3 0x735053705310))).map Grid.toRows)
private def box12184_11_gram51_run0 : Option (Grid 12) := box12184_11_gram51_run0Rows.map Grid.ofRows
private theorem box12184_11_gram51_run0_eq : (box12184_11_gram50_left.bind (run row12184Orientation.signs 3 0x735053705310)) = box12184_11_gram51_run0 := by decide +kernel

private theorem box12184_11_gram51_run : box12184_11_gram50_left.bind (run row12184Orientation.signs 3 0x735053705310) = box12184_11_gram51_run0 :=
  box12184_11_gram51_run0_eq

def box12184_11_gram51 : Tree 12 := .close 3 0x735053705310
private theorem box12184_11_gram51_checked : box12184_11_gram51.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram50_left = true :=
  Tree.checkToFrom_close_eq box12184_11_gram51_run (by decide +kernel)

private def box12184_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram50_right.bind (run row12184Orientation.signs 32 0x421040a840b68496217661a4869464988496a675653286b084b064b061b042a032a086b9b6a7b986a675637561b4653240b1a8b086b064b086b9b6a7b986a6756375b175b183a1838173b073a2536532513240a1a8b087b086b032a0b6a7a675b375637587b3b073a653a253653232a063705170a130512086b9a3b753b7b986b3756375b075a0756075a253b3a26052653232a053702170a25072505310))).map Grid.toRows)
private def box12184_11_gram52_run0 : Option (Grid 12) := box12184_11_gram52_run0Rows.map Grid.ofRows
private theorem box12184_11_gram52_run0_eq : (box12184_11_gram50_right.bind (run row12184Orientation.signs 32 0x421040a840b68496217661a4869464988496a675653286b084b064b061b042a032a086b9b6a7b986a675637561b4653240b1a8b086b064b086b9b6a7b986a6756375b175b183a1838173b073a2536532513240a1a8b087b086b032a0b6a7a675b375637587b3b073a653a253653232a063705170a130512086b9a3b753b7b986b3756375b075a0756075a253b3a26052653232a053702170a25072505310)) = box12184_11_gram52_run0 := by decide +kernel

private def box12184_11_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram52_run0.bind (run row12184Orientation.signs 32 0x421040a840b68496217661a4869464988496a675653286b084b064b061b042a032a086b9b6a7b986a675637561b4653240b1a8b086b064b086b9b6a7b986a6756375b175b183a1838173b073a2536532513240a1a8b087b086b032a0b6a7))).map Grid.toRows)
private def box12184_11_gram52_run32 : Option (Grid 12) := box12184_11_gram52_run32Rows.map Grid.ofRows
private theorem box12184_11_gram52_run32_eq : (box12184_11_gram52_run0.bind (run row12184Orientation.signs 32 0x421040a840b68496217661a4869464988496a675653286b084b064b061b042a032a086b9b6a7b986a675637561b4653240b1a8b086b064b086b9b6a7b986a6756375b175b183a1838173b073a2536532513240a1a8b087b086b032a0b6a7)) = box12184_11_gram52_run32 := by decide +kernel

private def box12184_11_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram52_run32.bind (run row12184Orientation.signs 15 0x421040a840b68496217661a4869464988496a675653286b084b064b061b0))).map Grid.toRows)
private def box12184_11_gram52_run64 : Option (Grid 12) := box12184_11_gram52_run64Rows.map Grid.ofRows
private theorem box12184_11_gram52_run64_eq : (box12184_11_gram52_run32.bind (run row12184Orientation.signs 15 0x421040a840b68496217661a4869464988496a675653286b084b064b061b0)) = box12184_11_gram52_run64 := by decide +kernel

private theorem box12184_11_gram52_run : box12184_11_gram50_right.bind (run row12184Orientation.signs 79 0x421040a840b68496217661a4869464988496a675653286b084b064b061b042a032a086b9b6a7b986a675637561b4653240b1a8b086b064b086b9b6a7b986a6756375b175b183a1838173b073a2536532513240a1a8b087b086b032a0b6a7a675b375637587b3b073a653a253653232a063705170a130512086b9a3b753b7b986b3756375b075a0756075a253b3a26052653232a053702170a25072505310) = box12184_11_gram52_run64 :=
  run_from_eq row12184Orientation.signs 32 47 0x421040a840b68496217661a4869464988496a675653286b084b064b061b042a032a086b9b6a7b986a675637561b4653240b1a8b086b064b086b9b6a7b986a6756375b175b183a1838173b073a2536532513240a1a8b087b086b032a0b6a7a675b375637587b3b073a653a253653232a063705170a130512086b9a3b753b7b986b3756375b075a0756075a253b3a26052653232a053702170a25072505310 box12184_11_gram52_run0_eq (run_from_eq row12184Orientation.signs 32 15 0x421040a840b68496217661a4869464988496a675653286b084b064b061b042a032a086b9b6a7b986a675637561b4653240b1a8b086b064b086b9b6a7b986a6756375b175b183a1838173b073a2536532513240a1a8b087b086b032a0b6a7 box12184_11_gram52_run32_eq (box12184_11_gram52_run64_eq))

def box12184_11_gram52 : Tree 12 := .close 79 0x421040a840b68496217661a4869464988496a675653286b084b064b061b042a032a086b9b6a7b986a675637561b4653240b1a8b086b064b086b9b6a7b986a6756375b175b183a1838173b073a2536532513240a1a8b087b086b032a0b6a7a675b375637587b3b073a653a253653232a063705170a130512086b9a3b753b7b986b3756375b075a0756075a253b3a26052653232a053702170a25072505310
private theorem box12184_11_gram52_checked : box12184_11_gram52.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram50_right = true :=
  Tree.checkToFrom_close_eq box12184_11_gram52_run (by decide +kernel)

def box12184_11_gram50 : Tree 12 := .split 7 0xb2a56370a250b0a5a07551707130 0 5 (151119506641516) box12184_11_gram51 box12184_11_gram52
private theorem box12184_11_gram50_checked : box12184_11_gram50.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram48_right = true :=
  Tree.checkToFrom_split_eq box12184_11_gram50_run box12184_11_gram50_left_eq box12184_11_gram50_right_eq box12184_11_gram51_checked box12184_11_gram52_checked

def box12184_11_gram48 : Tree 12 := .split 6 0x5310b0a5a075a05260525120 0 7 (141247229609602) box12184_11_gram49 box12184_11_gram50
private theorem box12184_11_gram48_checked : box12184_11_gram48.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram44_right = true :=
  Tree.checkToFrom_split_eq box12184_11_gram48_run box12184_11_gram48_left_eq box12184_11_gram48_right_eq box12184_11_gram49_checked box12184_11_gram50_checked

def box12184_11_gram44 : Tree 12 := .split 0 0x0 0 5 (139699185165478) box12184_11_gram45 box12184_11_gram48
theorem box12184_11_gram44_checked : box12184_11_gram44.checkToFrom row12184Orientation.signs (fun _ => false) box12184_11_gram43_left = true :=
  Tree.checkToFrom_split_eq box12184_11_gram44_run box12184_11_gram44_left_eq box12184_11_gram44_right_eq box12184_11_gram45_checked box12184_11_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
