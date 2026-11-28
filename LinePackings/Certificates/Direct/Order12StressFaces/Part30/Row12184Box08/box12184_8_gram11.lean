module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box08.Bounds

/-! # Gram checks for row 12184 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12184_8_gram11_run : box12184_8_gram10_left.bind (run row12184Orientation.signs 0 0x0) = box12184_8_gram10_left :=
  run_from_zero row12184Orientation.signs 0 box12184_8_gram10_left

private def box12184_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram10_left 0 0 0 5 (160892363325204) false).map Grid.toRows)
private def box12184_8_gram11_left : Option (Grid 12) := box12184_8_gram11_leftRows.map Grid.ofRows
private theorem box12184_8_gram11_left_eq : splitChild? row12184Orientation.signs box12184_8_gram10_left 0 0 0 5 (160892363325204) false = box12184_8_gram11_left := by decide +kernel

private def box12184_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram10_left 0 0 0 5 (160892363325204) true).map Grid.toRows)
private def box12184_8_gram11_right : Option (Grid 12) := box12184_8_gram11_rightRows.map Grid.ofRows
private theorem box12184_8_gram11_right_eq : splitChild? row12184Orientation.signs box12184_8_gram10_left 0 0 0 5 (160892363325204) true = box12184_8_gram11_right := by decide +kernel

private theorem box12184_8_gram12_run : box12184_8_gram11_left.bind (run row12184Orientation.signs 0 0x0) = box12184_8_gram11_left :=
  run_from_zero row12184Orientation.signs 0 box12184_8_gram11_left

private def box12184_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram11_left 0 0 0 7 (71693881273668) false).map Grid.toRows)
private def box12184_8_gram12_left : Option (Grid 12) := box12184_8_gram12_leftRows.map Grid.ofRows
private theorem box12184_8_gram12_left_eq : splitChild? row12184Orientation.signs box12184_8_gram11_left 0 0 0 7 (71693881273668) false = box12184_8_gram12_left := by decide +kernel

private def box12184_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram11_left 0 0 0 7 (71693881273668) true).map Grid.toRows)
private def box12184_8_gram12_right : Option (Grid 12) := box12184_8_gram12_rightRows.map Grid.ofRows
private theorem box12184_8_gram12_right_eq : splitChild? row12184Orientation.signs box12184_8_gram11_left 0 0 0 7 (71693881273668) true = box12184_8_gram12_right := by decide +kernel

private def box12184_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram12_left.bind (run row12184Orientation.signs 4 0x85b787a585708730))).map Grid.toRows)
private def box12184_8_gram13_run0 : Option (Grid 12) := box12184_8_gram13_run0Rows.map Grid.ofRows
private theorem box12184_8_gram13_run0_eq : (box12184_8_gram12_left.bind (run row12184Orientation.signs 4 0x85b787a585708730)) = box12184_8_gram13_run0 := by decide +kernel

private theorem box12184_8_gram13_run : box12184_8_gram12_left.bind (run row12184Orientation.signs 4 0x85b787a585708730) = box12184_8_gram13_run0 :=
  box12184_8_gram13_run0_eq

def box12184_8_gram13 : Tree 12 := .close 4 0x85b787a585708730
private theorem box12184_8_gram13_checked : box12184_8_gram13.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box12184_8_gram13_run (by decide +kernel)

private def box12184_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram12_right.bind (run row12184Orientation.signs 10 0x2170723051203210217072303210217072507130))).map Grid.toRows)
private def box12184_8_gram14_run0 : Option (Grid 12) := box12184_8_gram14_run0Rows.map Grid.ofRows
private theorem box12184_8_gram14_run0_eq : (box12184_8_gram12_right.bind (run row12184Orientation.signs 10 0x2170723051203210217072303210217072507130)) = box12184_8_gram14_run0 := by decide +kernel

private theorem box12184_8_gram14_run : box12184_8_gram12_right.bind (run row12184Orientation.signs 10 0x2170723051203210217072303210217072507130) = box12184_8_gram14_run0 :=
  box12184_8_gram14_run0_eq

private def box12184_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram14_run0 0 0 0 5 (137782141837352) false).map Grid.toRows)
private def box12184_8_gram14_left : Option (Grid 12) := box12184_8_gram14_leftRows.map Grid.ofRows
private theorem box12184_8_gram14_left_eq : splitChild? row12184Orientation.signs box12184_8_gram14_run0 0 0 0 5 (137782141837352) false = box12184_8_gram14_left := by decide +kernel

private def box12184_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram14_run0 0 0 0 5 (137782141837352) true).map Grid.toRows)
private def box12184_8_gram14_right : Option (Grid 12) := box12184_8_gram14_rightRows.map Grid.ofRows
private theorem box12184_8_gram14_right_eq : splitChild? row12184Orientation.signs box12184_8_gram14_run0 0 0 0 5 (137782141837352) true = box12184_8_gram14_right := by decide +kernel

private def box12184_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram14_left.bind (run row12184Orientation.signs 11 0x51202153513232705170217072503250512053103210))).map Grid.toRows)
private def box12184_8_gram15_run0 : Option (Grid 12) := box12184_8_gram15_run0Rows.map Grid.ofRows
private theorem box12184_8_gram15_run0_eq : (box12184_8_gram14_left.bind (run row12184Orientation.signs 11 0x51202153513232705170217072503250512053103210)) = box12184_8_gram15_run0 := by decide +kernel

private theorem box12184_8_gram15_run : box12184_8_gram14_left.bind (run row12184Orientation.signs 11 0x51202153513232705170217072503250512053103210) = box12184_8_gram15_run0 :=
  box12184_8_gram15_run0_eq

def box12184_8_gram15 : Tree 12 := .close 11 0x51202153513232705170217072503250512053103210
private theorem box12184_8_gram15_checked : box12184_8_gram15.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box12184_8_gram15_run (by decide +kernel)

private def box12184_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram14_right.bind (run row12184Orientation.signs 10 0x807387b0b075705353705320b0a5a05232707250))).map Grid.toRows)
private def box12184_8_gram16_run0 : Option (Grid 12) := box12184_8_gram16_run0Rows.map Grid.ofRows
private theorem box12184_8_gram16_run0_eq : (box12184_8_gram14_right.bind (run row12184Orientation.signs 10 0x807387b0b075705353705320b0a5a05232707250)) = box12184_8_gram16_run0 := by decide +kernel

private theorem box12184_8_gram16_run : box12184_8_gram14_right.bind (run row12184Orientation.signs 10 0x807387b0b075705353705320b0a5a05232707250) = box12184_8_gram16_run0 :=
  box12184_8_gram16_run0_eq

def box12184_8_gram16 : Tree 12 := .close 10 0x807387b0b075705353705320b0a5a05232707250
private theorem box12184_8_gram16_checked : box12184_8_gram16.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box12184_8_gram16_run (by decide +kernel)

def box12184_8_gram14 : Tree 12 := .split 10 0x2170723051203210217072303210217072507130 0 5 (137782141837352) box12184_8_gram15 box12184_8_gram16
private theorem box12184_8_gram14_checked : box12184_8_gram14.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box12184_8_gram14_run box12184_8_gram14_left_eq box12184_8_gram14_right_eq box12184_8_gram15_checked box12184_8_gram16_checked

def box12184_8_gram12 : Tree 12 := .split 0 0x0 0 7 (71693881273668) box12184_8_gram13 box12184_8_gram14
private theorem box12184_8_gram12_checked : box12184_8_gram12.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box12184_8_gram12_run box12184_8_gram12_left_eq box12184_8_gram12_right_eq box12184_8_gram13_checked box12184_8_gram14_checked

private def box12184_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram11_right.bind (run row12184Orientation.signs 1 0xa052))).map Grid.toRows)
private def box12184_8_gram17_run0 : Option (Grid 12) := box12184_8_gram17_run0Rows.map Grid.ofRows
private theorem box12184_8_gram17_run0_eq : (box12184_8_gram11_right.bind (run row12184Orientation.signs 1 0xa052)) = box12184_8_gram17_run0 := by decide +kernel

private theorem box12184_8_gram17_run : box12184_8_gram11_right.bind (run row12184Orientation.signs 1 0xa052) = box12184_8_gram17_run0 :=
  box12184_8_gram17_run0_eq

private def box12184_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram17_run0 0 0 0 7 (71693881273668) false).map Grid.toRows)
private def box12184_8_gram17_left : Option (Grid 12) := box12184_8_gram17_leftRows.map Grid.ofRows
private theorem box12184_8_gram17_left_eq : splitChild? row12184Orientation.signs box12184_8_gram17_run0 0 0 0 7 (71693881273668) false = box12184_8_gram17_left := by decide +kernel

private def box12184_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram17_run0 0 0 0 7 (71693881273668) true).map Grid.toRows)
private def box12184_8_gram17_right : Option (Grid 12) := box12184_8_gram17_rightRows.map Grid.ofRows
private theorem box12184_8_gram17_right_eq : splitChild? row12184Orientation.signs box12184_8_gram17_run0 0 0 0 7 (71693881273668) true = box12184_8_gram17_right := by decide +kernel

private def box12184_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram17_left.bind (run row12184Orientation.signs 16 0x2075708350727230321087b52130321085b785a7857032702170725087307230))).map Grid.toRows)
private def box12184_8_gram18_run0 : Option (Grid 12) := box12184_8_gram18_run0Rows.map Grid.ofRows
private theorem box12184_8_gram18_run0_eq : (box12184_8_gram17_left.bind (run row12184Orientation.signs 16 0x2075708350727230321087b52130321085b785a7857032702170725087307230)) = box12184_8_gram18_run0 := by decide +kernel

private theorem box12184_8_gram18_run : box12184_8_gram17_left.bind (run row12184Orientation.signs 16 0x2075708350727230321087b52130321085b785a7857032702170725087307230) = box12184_8_gram18_run0 :=
  box12184_8_gram18_run0_eq

def box12184_8_gram18 : Tree 12 := .close 16 0x2075708350727230321087b52130321085b785a7857032702170725087307230
private theorem box12184_8_gram18_checked : box12184_8_gram18.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box12184_8_gram18_run (by decide +kernel)

private theorem box12184_8_gram19_run : box12184_8_gram17_right.bind (run row12184Orientation.signs 0 0x0) = box12184_8_gram17_right :=
  run_from_zero row12184Orientation.signs 0 box12184_8_gram17_right

private def box12184_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram17_right 0 0 0 5 (184002584813056) false).map Grid.toRows)
private def box12184_8_gram19_left : Option (Grid 12) := box12184_8_gram19_leftRows.map Grid.ofRows
private theorem box12184_8_gram19_left_eq : splitChild? row12184Orientation.signs box12184_8_gram17_right 0 0 0 5 (184002584813056) false = box12184_8_gram19_left := by decide +kernel

private def box12184_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram17_right 0 0 0 5 (184002584813056) true).map Grid.toRows)
private def box12184_8_gram19_right : Option (Grid 12) := box12184_8_gram19_rightRows.map Grid.ofRows
private theorem box12184_8_gram19_right_eq : splitChild? row12184Orientation.signs box12184_8_gram17_right 0 0 0 5 (184002584813056) true = box12184_8_gram19_right := by decide +kernel

private def box12184_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram19_left.bind (run row12184Orientation.signs 32 0x649886a78496a6758694a6536571652187b086b084b064b06170217051b740b684966375b07561b460b47083b0738073607240b172617251652187b086b064b051702170713051b761b461a4b183a1837083b073607240b1a671725187b064b061705170217071305310a3b751b7a675b375b175b07560b4b183a1837083b07365b2607240b1725187b0537051702170b375b075b1837083b073725187b0537051702170713072baa3b753b751b7b387b075b1837083b073403187b061b051a0b170a25071306120b387b075a075b1837083b07387b02170725087308130b387b07570838173807387b0b075b0a5a075))).map Grid.toRows)
private def box12184_8_gram20_run0 : Option (Grid 12) := box12184_8_gram20_run0Rows.map Grid.ofRows
private theorem box12184_8_gram20_run0_eq : (box12184_8_gram19_left.bind (run row12184Orientation.signs 32 0x649886a78496a6758694a6536571652187b086b084b064b06170217051b740b684966375b07561b460b47083b0738073607240b172617251652187b086b064b051702170713051b761b461a4b183a1837083b073607240b1a671725187b064b061705170217071305310a3b751b7a675b375b175b07560b4b183a1837083b07365b2607240b1725187b0537051702170b375b075b1837083b073725187b0537051702170713072baa3b753b751b7b387b075b1837083b073403187b061b051a0b170a25071306120b387b075a075b1837083b07387b02170725087308130b387b07570838173807387b0b075b0a5a075)) = box12184_8_gram20_run0 := by decide +kernel

private def box12184_8_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram20_run0.bind (run row12184Orientation.signs 32 0x649886a78496a6758694a6536571652187b086b084b064b06170217051b740b684966375b07561b460b47083b0738073607240b172617251652187b086b064b051702170713051b761b461a4b183a1837083b073607240b1a671725187b064b061705170217071305310a3b751b7a675b375b175b07560b4b183a1837083b07365b2607240b1725187b0537051702170b375b075b1837083b073725187b0537051702170713072baa3b753b751b7b387))).map Grid.toRows)
private def box12184_8_gram20_run32 : Option (Grid 12) := box12184_8_gram20_run32Rows.map Grid.ofRows
private theorem box12184_8_gram20_run32_eq : (box12184_8_gram20_run0.bind (run row12184Orientation.signs 32 0x649886a78496a6758694a6536571652187b086b084b064b06170217051b740b684966375b07561b460b47083b0738073607240b172617251652187b086b064b051702170713051b761b461a4b183a1837083b073607240b1a671725187b064b061705170217071305310a3b751b7a675b375b175b07560b4b183a1837083b07365b2607240b1725187b0537051702170b375b075b1837083b073725187b0537051702170713072baa3b753b751b7b387)) = box12184_8_gram20_run32 := by decide +kernel

private def box12184_8_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram20_run32.bind (run row12184Orientation.signs 32 0x649886a78496a6758694a6536571652187b086b084b064b06170217051b740b684966375b07561b460b47083b0738073607240b172617251652187b086b064b051702170713051b761b461a4b183a1837083b073607240b1a671725187b064b061705170217071305310a3b751b7a675))).map Grid.toRows)
private def box12184_8_gram20_run64 : Option (Grid 12) := box12184_8_gram20_run64Rows.map Grid.ofRows
private theorem box12184_8_gram20_run64_eq : (box12184_8_gram20_run32.bind (run row12184Orientation.signs 32 0x649886a78496a6758694a6536571652187b086b084b064b06170217051b740b684966375b07561b460b47083b0738073607240b172617251652187b086b064b051702170713051b761b461a4b183a1837083b073607240b1a671725187b064b061705170217071305310a3b751b7a675)) = box12184_8_gram20_run64 := by decide +kernel

private def box12184_8_gram20_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram20_run64.bind (run row12184Orientation.signs 24 0x649886a78496a6758694a6536571652187b086b084b064b06170217051b740b684966375b07561b460b47083b0738073))).map Grid.toRows)
private def box12184_8_gram20_run96 : Option (Grid 12) := box12184_8_gram20_run96Rows.map Grid.ofRows
private theorem box12184_8_gram20_run96_eq : (box12184_8_gram20_run64.bind (run row12184Orientation.signs 24 0x649886a78496a6758694a6536571652187b086b084b064b06170217051b740b684966375b07561b460b47083b0738073)) = box12184_8_gram20_run96 := by decide +kernel

private theorem box12184_8_gram20_run : box12184_8_gram19_left.bind (run row12184Orientation.signs 120 0x649886a78496a6758694a6536571652187b086b084b064b06170217051b740b684966375b07561b460b47083b0738073607240b172617251652187b086b064b051702170713051b761b461a4b183a1837083b073607240b1a671725187b064b061705170217071305310a3b751b7a675b375b175b07560b4b183a1837083b07365b2607240b1725187b0537051702170b375b075b1837083b073725187b0537051702170713072baa3b753b751b7b387b075b1837083b073403187b061b051a0b170a25071306120b387b075a075b1837083b07387b02170725087308130b387b07570838173807387b0b075b0a5a075) = box12184_8_gram20_run96 :=
  run_from_eq row12184Orientation.signs 32 88 0x649886a78496a6758694a6536571652187b086b084b064b06170217051b740b684966375b07561b460b47083b0738073607240b172617251652187b086b064b051702170713051b761b461a4b183a1837083b073607240b1a671725187b064b061705170217071305310a3b751b7a675b375b175b07560b4b183a1837083b07365b2607240b1725187b0537051702170b375b075b1837083b073725187b0537051702170713072baa3b753b751b7b387b075b1837083b073403187b061b051a0b170a25071306120b387b075a075b1837083b07387b02170725087308130b387b07570838173807387b0b075b0a5a075 box12184_8_gram20_run0_eq (run_from_eq row12184Orientation.signs 32 56 0x649886a78496a6758694a6536571652187b086b084b064b06170217051b740b684966375b07561b460b47083b0738073607240b172617251652187b086b064b051702170713051b761b461a4b183a1837083b073607240b1a671725187b064b061705170217071305310a3b751b7a675b375b175b07560b4b183a1837083b07365b2607240b1725187b0537051702170b375b075b1837083b073725187b0537051702170713072baa3b753b751b7b387 box12184_8_gram20_run32_eq (run_from_eq row12184Orientation.signs 32 24 0x649886a78496a6758694a6536571652187b086b084b064b06170217051b740b684966375b07561b460b47083b0738073607240b172617251652187b086b064b051702170713051b761b461a4b183a1837083b073607240b1a671725187b064b061705170217071305310a3b751b7a675 box12184_8_gram20_run64_eq (box12184_8_gram20_run96_eq)))

def box12184_8_gram20 : Tree 12 := .close 120 0x649886a78496a6758694a6536571652187b086b084b064b06170217051b740b684966375b07561b460b47083b0738073607240b172617251652187b086b064b051702170713051b761b461a4b183a1837083b073607240b1a671725187b064b061705170217071305310a3b751b7a675b375b175b07560b4b183a1837083b07365b2607240b1725187b0537051702170b375b075b1837083b073725187b0537051702170713072baa3b753b751b7b387b075b1837083b073403187b061b051a0b170a25071306120b387b075a075b1837083b07387b02170725087308130b387b07570838173807387b0b075b0a5a075
private theorem box12184_8_gram20_checked : box12184_8_gram20.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box12184_8_gram20_run (by decide +kernel)

private def box12184_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram19_right.bind (run row12184Orientation.signs 4 0x2170a07560525120))).map Grid.toRows)
private def box12184_8_gram21_run0 : Option (Grid 12) := box12184_8_gram21_run0Rows.map Grid.ofRows
private theorem box12184_8_gram21_run0_eq : (box12184_8_gram19_right.bind (run row12184Orientation.signs 4 0x2170a07560525120)) = box12184_8_gram21_run0 := by decide +kernel

private theorem box12184_8_gram21_run : box12184_8_gram19_right.bind (run row12184Orientation.signs 4 0x2170a07560525120) = box12184_8_gram21_run0 :=
  box12184_8_gram21_run0_eq

private def box12184_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram21_run0 0 0 0 7 (94263702111541) false).map Grid.toRows)
private def box12184_8_gram21_left : Option (Grid 12) := box12184_8_gram21_leftRows.map Grid.ofRows
private theorem box12184_8_gram21_left_eq : splitChild? row12184Orientation.signs box12184_8_gram21_run0 0 0 0 7 (94263702111541) false = box12184_8_gram21_left := by decide +kernel

private def box12184_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram21_run0 0 0 0 7 (94263702111541) true).map Grid.toRows)
private def box12184_8_gram21_right : Option (Grid 12) := box12184_8_gram21_rightRows.map Grid.ofRows
private theorem box12184_8_gram21_right_eq : splitChild? row12184Orientation.signs box12184_8_gram21_run0 0 0 0 7 (94263702111541) true = box12184_8_gram21_right := by decide +kernel

private def box12184_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram21_left.bind (run row12184Orientation.signs 32 0x615454a3546365726372537261725172726172513270517071302130532043106498a3b786a7b38740b68496b675a675b07561b4b183708340316521432187b086b084b064b086708170617087304210321040b6b375b07561b460b461a48073607242a1a671a2514031b321432187b064b042b0617072302130532043104210321040b6b0a5a675b175a0756072a05240a13270217072303210b1a5b275a275a175b07572515170217072507230713061203210))).map Grid.toRows)
private def box12184_8_gram22_run0 : Option (Grid 12) := box12184_8_gram22_run0Rows.map Grid.ofRows
private theorem box12184_8_gram22_run0_eq : (box12184_8_gram21_left.bind (run row12184Orientation.signs 32 0x615454a3546365726372537261725172726172513270517071302130532043106498a3b786a7b38740b68496b675a675b07561b4b183708340316521432187b086b084b064b086708170617087304210321040b6b375b07561b460b461a48073607242a1a671a2514031b321432187b064b042b0617072302130532043104210321040b6b0a5a675b175a0756072a05240a13270217072303210b1a5b275a275a175b07572515170217072507230713061203210)) = box12184_8_gram22_run0 := by decide +kernel

private def box12184_8_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram22_run0.bind (run row12184Orientation.signs 32 0x615454a3546365726372537261725172726172513270517071302130532043106498a3b786a7b38740b68496b675a675b07561b4b183708340316521432187b086b084b064b086708170617087304210321040b6b375b07561b460b461a48073607242a1a671a2514031b321432187b064b042b0))).map Grid.toRows)
private def box12184_8_gram22_run32 : Option (Grid 12) := box12184_8_gram22_run32Rows.map Grid.ofRows
private theorem box12184_8_gram22_run32_eq : (box12184_8_gram22_run0.bind (run row12184Orientation.signs 32 0x615454a3546365726372537261725172726172513270517071302130532043106498a3b786a7b38740b68496b675a675b07561b4b183708340316521432187b086b084b064b086708170617087304210321040b6b375b07561b460b461a48073607242a1a671a2514031b321432187b064b042b0)) = box12184_8_gram22_run32 := by decide +kernel

private def box12184_8_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram22_run32.bind (run row12184Orientation.signs 26 0x615454a3546365726372537261725172726172513270517071302130532043106498a3b786a7b38740b68496b675a675b07561b4))).map Grid.toRows)
private def box12184_8_gram22_run64 : Option (Grid 12) := box12184_8_gram22_run64Rows.map Grid.ofRows
private theorem box12184_8_gram22_run64_eq : (box12184_8_gram22_run32.bind (run row12184Orientation.signs 26 0x615454a3546365726372537261725172726172513270517071302130532043106498a3b786a7b38740b68496b675a675b07561b4)) = box12184_8_gram22_run64 := by decide +kernel

private theorem box12184_8_gram22_run : box12184_8_gram21_left.bind (run row12184Orientation.signs 90 0x615454a3546365726372537261725172726172513270517071302130532043106498a3b786a7b38740b68496b675a675b07561b4b183708340316521432187b086b084b064b086708170617087304210321040b6b375b07561b460b461a48073607242a1a671a2514031b321432187b064b042b0617072302130532043104210321040b6b0a5a675b175a0756072a05240a13270217072303210b1a5b275a275a175b07572515170217072507230713061203210) = box12184_8_gram22_run64 :=
  run_from_eq row12184Orientation.signs 32 58 0x615454a3546365726372537261725172726172513270517071302130532043106498a3b786a7b38740b68496b675a675b07561b4b183708340316521432187b086b084b064b086708170617087304210321040b6b375b07561b460b461a48073607242a1a671a2514031b321432187b064b042b0617072302130532043104210321040b6b0a5a675b175a0756072a05240a13270217072303210b1a5b275a275a175b07572515170217072507230713061203210 box12184_8_gram22_run0_eq (run_from_eq row12184Orientation.signs 32 26 0x615454a3546365726372537261725172726172513270517071302130532043106498a3b786a7b38740b68496b675a675b07561b4b183708340316521432187b086b084b064b086708170617087304210321040b6b375b07561b460b461a48073607242a1a671a2514031b321432187b064b042b0 box12184_8_gram22_run32_eq (box12184_8_gram22_run64_eq))

def box12184_8_gram22 : Tree 12 := .close 90 0x615454a3546365726372537261725172726172513270517071302130532043106498a3b786a7b38740b68496b675a675b07561b4b183708340316521432187b086b084b064b086708170617087304210321040b6b375b07561b460b461a48073607242a1a671a2514031b321432187b064b042b0617072302130532043104210321040b6b0a5a675b175a0756072a05240a13270217072303210b1a5b275a275a175b07572515170217072507230713061203210
private theorem box12184_8_gram22_checked : box12184_8_gram22.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box12184_8_gram22_run (by decide +kernel)

private def box12184_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram21_right.bind (run row12184Orientation.signs 4 0x6120637021707130))).map Grid.toRows)
private def box12184_8_gram23_run0 : Option (Grid 12) := box12184_8_gram23_run0Rows.map Grid.ofRows
private theorem box12184_8_gram23_run0_eq : (box12184_8_gram21_right.bind (run row12184Orientation.signs 4 0x6120637021707130)) = box12184_8_gram23_run0 := by decide +kernel

private theorem box12184_8_gram23_run : box12184_8_gram21_right.bind (run row12184Orientation.signs 4 0x6120637021707130) = box12184_8_gram23_run0 :=
  box12184_8_gram23_run0_eq

private def box12184_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram23_run0 0 0 0 5 (195557695556982) false).map Grid.toRows)
private def box12184_8_gram23_left : Option (Grid 12) := box12184_8_gram23_leftRows.map Grid.ofRows
private theorem box12184_8_gram23_left_eq : splitChild? row12184Orientation.signs box12184_8_gram23_run0 0 0 0 5 (195557695556982) false = box12184_8_gram23_left := by decide +kernel

private def box12184_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram23_run0 0 0 0 5 (195557695556982) true).map Grid.toRows)
private def box12184_8_gram23_right : Option (Grid 12) := box12184_8_gram23_rightRows.map Grid.ofRows
private theorem box12184_8_gram23_right_eq : splitChild? row12184Orientation.signs box12184_8_gram23_run0 0 0 0 5 (195557695556982) true = box12184_8_gram23_right := by decide +kernel

private def box12184_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram23_left.bind (run row12184Orientation.signs 32 0x217661a464b021706498b6a786a78496a6757261652184b0217086b940b6b986a6b57261652186b064b061702170607240b1726161b461a4b1838073a67187b064b06170217081b7a675b375b175b0756052653240a17251327021705310321053b7b3a5b1a5b0a5a175a075a052725153705170217072505310))).map Grid.toRows)
private def box12184_8_gram24_run0 : Option (Grid 12) := box12184_8_gram24_run0Rows.map Grid.ofRows
private theorem box12184_8_gram24_run0_eq : (box12184_8_gram23_left.bind (run row12184Orientation.signs 32 0x217661a464b021706498b6a786a78496a6757261652184b0217086b940b6b986a6b57261652186b064b061702170607240b1726161b461a4b1838073a67187b064b06170217081b7a675b375b175b0756052653240a17251327021705310321053b7b3a5b1a5b0a5a175a075a052725153705170217072505310)) = box12184_8_gram24_run0 := by decide +kernel

private def box12184_8_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram24_run0.bind (run row12184Orientation.signs 29 0x217661a464b021706498b6a786a78496a6757261652184b0217086b940b6b986a6b57261652186b064b061702170607240b1726161b461a4b183))).map Grid.toRows)
private def box12184_8_gram24_run32 : Option (Grid 12) := box12184_8_gram24_run32Rows.map Grid.ofRows
private theorem box12184_8_gram24_run32_eq : (box12184_8_gram24_run0.bind (run row12184Orientation.signs 29 0x217661a464b021706498b6a786a78496a6757261652184b0217086b940b6b986a6b57261652186b064b061702170607240b1726161b461a4b183)) = box12184_8_gram24_run32 := by decide +kernel

private theorem box12184_8_gram24_run : box12184_8_gram23_left.bind (run row12184Orientation.signs 61 0x217661a464b021706498b6a786a78496a6757261652184b0217086b940b6b986a6b57261652186b064b061702170607240b1726161b461a4b1838073a67187b064b06170217081b7a675b375b175b0756052653240a17251327021705310321053b7b3a5b1a5b0a5a175a075a052725153705170217072505310) = box12184_8_gram24_run32 :=
  run_from_eq row12184Orientation.signs 32 29 0x217661a464b021706498b6a786a78496a6757261652184b0217086b940b6b986a6b57261652186b064b061702170607240b1726161b461a4b1838073a67187b064b06170217081b7a675b375b175b0756052653240a17251327021705310321053b7b3a5b1a5b0a5a175a075a052725153705170217072505310 box12184_8_gram24_run0_eq (box12184_8_gram24_run32_eq)

def box12184_8_gram24 : Tree 12 := .close 61 0x217661a464b021706498b6a786a78496a6757261652184b0217086b940b6b986a6b57261652186b064b061702170607240b1726161b461a4b1838073a67187b064b06170217081b7a675b375b175b0756052653240a17251327021705310321053b7b3a5b1a5b0a5a175a075a052725153705170217072505310
private theorem box12184_8_gram24_checked : box12184_8_gram24.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box12184_8_gram24_run (by decide +kernel)

private def box12184_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram23_right.bind (run row12184Orientation.signs 29 0x605272612170652060717261637561b464b06052653240b1b175b0756170a25053103210b1a5b0a5a1756175a0756075a0525170217072505120))).map Grid.toRows)
private def box12184_8_gram25_run0 : Option (Grid 12) := box12184_8_gram25_run0Rows.map Grid.ofRows
private theorem box12184_8_gram25_run0_eq : (box12184_8_gram23_right.bind (run row12184Orientation.signs 29 0x605272612170652060717261637561b464b06052653240b1b175b0756170a25053103210b1a5b0a5a1756175a0756075a0525170217072505120)) = box12184_8_gram25_run0 := by decide +kernel

private theorem box12184_8_gram25_run : box12184_8_gram23_right.bind (run row12184Orientation.signs 29 0x605272612170652060717261637561b464b06052653240b1b175b0756170a25053103210b1a5b0a5a1756175a0756075a0525170217072505120) = box12184_8_gram25_run0 :=
  box12184_8_gram25_run0_eq

private def box12184_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram25_run0 0 0 0 7 (105548612530478) false).map Grid.toRows)
private def box12184_8_gram25_left : Option (Grid 12) := box12184_8_gram25_leftRows.map Grid.ofRows
private theorem box12184_8_gram25_left_eq : splitChild? row12184Orientation.signs box12184_8_gram25_run0 0 0 0 7 (105548612530478) false = box12184_8_gram25_left := by decide +kernel

private def box12184_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_8_gram25_run0 0 0 0 7 (105548612530478) true).map Grid.toRows)
private def box12184_8_gram25_right : Option (Grid 12) := box12184_8_gram25_rightRows.map Grid.ofRows
private theorem box12184_8_gram25_right_eq : splitChild? row12184Orientation.signs box12184_8_gram25_run0 0 0 0 7 (105548612530478) true = box12184_8_gram25_right := by decide +kernel

private def box12184_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram25_left.bind (run row12184Orientation.signs 8 0x20755062657160717261517021707130))).map Grid.toRows)
private def box12184_8_gram26_run0 : Option (Grid 12) := box12184_8_gram26_run0Rows.map Grid.ofRows
private theorem box12184_8_gram26_run0_eq : (box12184_8_gram25_left.bind (run row12184Orientation.signs 8 0x20755062657160717261517021707130)) = box12184_8_gram26_run0 := by decide +kernel

private theorem box12184_8_gram26_run : box12184_8_gram25_left.bind (run row12184Orientation.signs 8 0x20755062657160717261517021707130) = box12184_8_gram26_run0 :=
  box12184_8_gram26_run0_eq

def box12184_8_gram26 : Tree 12 := .close 8 0x20755062657160717261517021707130
private theorem box12184_8_gram26_checked : box12184_8_gram26.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box12184_8_gram26_run (by decide +kernel)

private def box12184_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram25_right.bind (run row12184Orientation.signs 32 0xa164a1726172a63264b1726163216370327061702170a1b7b6a7a2b572b5b2a5a675b275a275b17561b4a65351726052653264b1b671b27160717261637032706170217072507130))).map Grid.toRows)
private def box12184_8_gram27_run0 : Option (Grid 12) := box12184_8_gram27_run0Rows.map Grid.ofRows
private theorem box12184_8_gram27_run0_eq : (box12184_8_gram25_right.bind (run row12184Orientation.signs 32 0xa164a1726172a63264b1726163216370327061702170a1b7b6a7a2b572b5b2a5a675b275a275b17561b4a65351726052653264b1b671b27160717261637032706170217072507130)) = box12184_8_gram27_run0 := by decide +kernel

private def box12184_8_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_8_gram27_run0.bind (run row12184Orientation.signs 4 0xa164a1726172a632))).map Grid.toRows)
private def box12184_8_gram27_run32 : Option (Grid 12) := box12184_8_gram27_run32Rows.map Grid.ofRows
private theorem box12184_8_gram27_run32_eq : (box12184_8_gram27_run0.bind (run row12184Orientation.signs 4 0xa164a1726172a632)) = box12184_8_gram27_run32 := by decide +kernel

private theorem box12184_8_gram27_run : box12184_8_gram25_right.bind (run row12184Orientation.signs 36 0xa164a1726172a63264b1726163216370327061702170a1b7b6a7a2b572b5b2a5a675b275a275b17561b4a65351726052653264b1b671b27160717261637032706170217072507130) = box12184_8_gram27_run32 :=
  run_from_eq row12184Orientation.signs 32 4 0xa164a1726172a63264b1726163216370327061702170a1b7b6a7a2b572b5b2a5a675b275a275b17561b4a65351726052653264b1b671b27160717261637032706170217072507130 box12184_8_gram27_run0_eq (box12184_8_gram27_run32_eq)

def box12184_8_gram27 : Tree 12 := .close 36 0xa164a1726172a63264b1726163216370327061702170a1b7b6a7a2b572b5b2a5a675b275a275b17561b4a65351726052653264b1b671b27160717261637032706170217072507130
private theorem box12184_8_gram27_checked : box12184_8_gram27.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box12184_8_gram27_run (by decide +kernel)

def box12184_8_gram25 : Tree 12 := .split 29 0x605272612170652060717261637561b464b06052653240b1b175b0756170a25053103210b1a5b0a5a1756175a0756075a0525170217072505120 0 7 (105548612530478) box12184_8_gram26 box12184_8_gram27
private theorem box12184_8_gram25_checked : box12184_8_gram25.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram23_right = true :=
  Tree.checkToFrom_split_eq box12184_8_gram25_run box12184_8_gram25_left_eq box12184_8_gram25_right_eq box12184_8_gram26_checked box12184_8_gram27_checked

def box12184_8_gram23 : Tree 12 := .split 4 0x6120637021707130 0 5 (195557695556982) box12184_8_gram24 box12184_8_gram25
private theorem box12184_8_gram23_checked : box12184_8_gram23.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram21_right = true :=
  Tree.checkToFrom_split_eq box12184_8_gram23_run box12184_8_gram23_left_eq box12184_8_gram23_right_eq box12184_8_gram24_checked box12184_8_gram25_checked

def box12184_8_gram21 : Tree 12 := .split 4 0x2170a07560525120 0 7 (94263702111541) box12184_8_gram22 box12184_8_gram23
private theorem box12184_8_gram21_checked : box12184_8_gram21.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram19_right = true :=
  Tree.checkToFrom_split_eq box12184_8_gram21_run box12184_8_gram21_left_eq box12184_8_gram21_right_eq box12184_8_gram22_checked box12184_8_gram23_checked

def box12184_8_gram19 : Tree 12 := .split 0 0x0 0 5 (184002584813056) box12184_8_gram20 box12184_8_gram21
private theorem box12184_8_gram19_checked : box12184_8_gram19.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box12184_8_gram19_run box12184_8_gram19_left_eq box12184_8_gram19_right_eq box12184_8_gram20_checked box12184_8_gram21_checked

def box12184_8_gram17 : Tree 12 := .split 1 0xa052 0 7 (71693881273668) box12184_8_gram18 box12184_8_gram19
private theorem box12184_8_gram17_checked : box12184_8_gram17.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box12184_8_gram17_run box12184_8_gram17_left_eq box12184_8_gram17_right_eq box12184_8_gram18_checked box12184_8_gram19_checked

def box12184_8_gram11 : Tree 12 := .split 0 0x0 0 5 (160892363325204) box12184_8_gram12 box12184_8_gram17
theorem box12184_8_gram11_checked : box12184_8_gram11.checkToFrom row12184Orientation.signs (fun _ => false) box12184_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box12184_8_gram11_run box12184_8_gram11_left_eq box12184_8_gram11_right_eq box12184_8_gram12_checked box12184_8_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
