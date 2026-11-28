module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box15.Bounds

/-! # Gram checks for row 12184 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12184_15_gram20_run : box12184_15_gram19_left.bind (run row12184Orientation.signs 0 0x0) = box12184_15_gram19_left :=
  run_from_zero row12184Orientation.signs 0 box12184_15_gram19_left

private def box12184_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram19_left 0 0 0 7 (77740127095028) false).map Grid.toRows)
private def box12184_15_gram20_left : Option (Grid 12) := box12184_15_gram20_leftRows.map Grid.ofRows
private theorem box12184_15_gram20_left_eq : splitChild? row12184Orientation.signs box12184_15_gram19_left 0 0 0 7 (77740127095028) false = box12184_15_gram20_left := by decide +kernel

private def box12184_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram19_left 0 0 0 7 (77740127095028) true).map Grid.toRows)
private def box12184_15_gram20_right : Option (Grid 12) := box12184_15_gram20_rightRows.map Grid.ofRows
private theorem box12184_15_gram20_right_eq : splitChild? row12184Orientation.signs box12184_15_gram19_left 0 0 0 7 (77740127095028) true = box12184_15_gram20_right := by decide +kernel

private def box12184_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram20_left.bind (run row12184Orientation.signs 6 0x758085b785a787a585708730))).map Grid.toRows)
private def box12184_15_gram21_run0 : Option (Grid 12) := box12184_15_gram21_run0Rows.map Grid.ofRows
private theorem box12184_15_gram21_run0_eq : (box12184_15_gram20_left.bind (run row12184Orientation.signs 6 0x758085b785a787a585708730)) = box12184_15_gram21_run0 := by decide +kernel

private theorem box12184_15_gram21_run : box12184_15_gram20_left.bind (run row12184Orientation.signs 6 0x758085b785a787a585708730) = box12184_15_gram21_run0 :=
  box12184_15_gram21_run0_eq

def box12184_15_gram21 : Tree 12 := .close 6 0x758085b785a787a585708730
private theorem box12184_15_gram21_checked : box12184_15_gram21.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box12184_15_gram21_run (by decide +kernel)

private def box12184_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram20_right.bind (run row12184Orientation.signs 5 0xa183b073817021707130))).map Grid.toRows)
private def box12184_15_gram22_run0 : Option (Grid 12) := box12184_15_gram22_run0Rows.map Grid.ofRows
private theorem box12184_15_gram22_run0_eq : (box12184_15_gram20_right.bind (run row12184Orientation.signs 5 0xa183b073817021707130)) = box12184_15_gram22_run0 := by decide +kernel

private theorem box12184_15_gram22_run : box12184_15_gram20_right.bind (run row12184Orientation.signs 5 0xa183b073817021707130) = box12184_15_gram22_run0 :=
  box12184_15_gram22_run0_eq

private def box12184_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram22_run0 0 0 0 5 (142265425513499) false).map Grid.toRows)
private def box12184_15_gram22_left : Option (Grid 12) := box12184_15_gram22_leftRows.map Grid.ofRows
private theorem box12184_15_gram22_left_eq : splitChild? row12184Orientation.signs box12184_15_gram22_run0 0 0 0 5 (142265425513499) false = box12184_15_gram22_left := by decide +kernel

private def box12184_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram22_run0 0 0 0 5 (142265425513499) true).map Grid.toRows)
private def box12184_15_gram22_right : Option (Grid 12) := box12184_15_gram22_rightRows.map Grid.ofRows
private theorem box12184_15_gram22_right_eq : splitChild? row12184Orientation.signs box12184_15_gram22_run0 0 0 0 5 (142265425513499) true = box12184_15_gram22_right := by decide +kernel

private def box12184_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram22_left.bind (run row12184Orientation.signs 9 0x8073705387b05310b0a5a075a05151705120))).map Grid.toRows)
private def box12184_15_gram23_run0 : Option (Grid 12) := box12184_15_gram23_run0Rows.map Grid.ofRows
private theorem box12184_15_gram23_run0_eq : (box12184_15_gram22_left.bind (run row12184Orientation.signs 9 0x8073705387b05310b0a5a075a05151705120)) = box12184_15_gram23_run0 := by decide +kernel

private theorem box12184_15_gram23_run : box12184_15_gram22_left.bind (run row12184Orientation.signs 9 0x8073705387b05310b0a5a075a05151705120) = box12184_15_gram23_run0 :=
  box12184_15_gram23_run0_eq

def box12184_15_gram23 : Tree 12 := .close 9 0x8073705387b05310b0a5a075a05151705120
private theorem box12184_15_gram23_checked : box12184_15_gram23.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box12184_15_gram23_run (by decide +kernel)

private def box12184_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram22_right.bind (run row12184Orientation.signs 32 0x649886a784a78496a8b5a6758571745187b064b0867087308130713085b751b7b07560b454a37083b0738073607240b14351725187b064b051702170873071305310a3b751b7b075b1837083b0738073607240b154a1725187b0b375b175a175b075a1837083b073437187b07130531086b9a3b751b7b9a7b075b1837083807387b081b02170b375b183b073b3a5b175725181a05310b1a5a17551705120217072baa075a250a0b7b075b0a5a075a0527250))).map Grid.toRows)
private def box12184_15_gram24_run0 : Option (Grid 12) := box12184_15_gram24_run0Rows.map Grid.ofRows
private theorem box12184_15_gram24_run0_eq : (box12184_15_gram22_right.bind (run row12184Orientation.signs 32 0x649886a784a78496a8b5a6758571745187b064b0867087308130713085b751b7b07560b454a37083b0738073607240b14351725187b064b051702170873071305310a3b751b7b075b1837083b0738073607240b154a1725187b0b375b175a175b075a1837083b073437187b07130531086b9a3b751b7b9a7b075b1837083807387b081b02170b375b183b073b3a5b175725181a05310b1a5a17551705120217072baa075a250a0b7b075b0a5a075a0527250)) = box12184_15_gram24_run0 := by decide +kernel

private def box12184_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram24_run0.bind (run row12184Orientation.signs 32 0x649886a784a78496a8b5a6758571745187b064b0867087308130713085b751b7b07560b454a37083b0738073607240b14351725187b064b051702170873071305310a3b751b7b075b1837083b0738073607240b154a1725187b0b375b175a175b075a1837083b073437187b07130531086b9))).map Grid.toRows)
private def box12184_15_gram24_run32 : Option (Grid 12) := box12184_15_gram24_run32Rows.map Grid.ofRows
private theorem box12184_15_gram24_run32_eq : (box12184_15_gram24_run0.bind (run row12184Orientation.signs 32 0x649886a784a78496a8b5a6758571745187b064b0867087308130713085b751b7b07560b454a37083b0738073607240b14351725187b064b051702170873071305310a3b751b7b075b1837083b0738073607240b154a1725187b0b375b175a175b075a1837083b073437187b07130531086b9)) = box12184_15_gram24_run32 := by decide +kernel

private def box12184_15_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram24_run32.bind (run row12184Orientation.signs 25 0x649886a784a78496a8b5a6758571745187b064b0867087308130713085b751b7b07560b454a37083b0738073607240b14351))).map Grid.toRows)
private def box12184_15_gram24_run64 : Option (Grid 12) := box12184_15_gram24_run64Rows.map Grid.ofRows
private theorem box12184_15_gram24_run64_eq : (box12184_15_gram24_run32.bind (run row12184Orientation.signs 25 0x649886a784a78496a8b5a6758571745187b064b0867087308130713085b751b7b07560b454a37083b0738073607240b14351)) = box12184_15_gram24_run64 := by decide +kernel

private theorem box12184_15_gram24_run : box12184_15_gram22_right.bind (run row12184Orientation.signs 89 0x649886a784a78496a8b5a6758571745187b064b0867087308130713085b751b7b07560b454a37083b0738073607240b14351725187b064b051702170873071305310a3b751b7b075b1837083b0738073607240b154a1725187b0b375b175a175b075a1837083b073437187b07130531086b9a3b751b7b9a7b075b1837083807387b081b02170b375b183b073b3a5b175725181a05310b1a5a17551705120217072baa075a250a0b7b075b0a5a075a0527250) = box12184_15_gram24_run64 :=
  run_from_eq row12184Orientation.signs 32 57 0x649886a784a78496a8b5a6758571745187b064b0867087308130713085b751b7b07560b454a37083b0738073607240b14351725187b064b051702170873071305310a3b751b7b075b1837083b0738073607240b154a1725187b0b375b175a175b075a1837083b073437187b07130531086b9a3b751b7b9a7b075b1837083807387b081b02170b375b183b073b3a5b175725181a05310b1a5a17551705120217072baa075a250a0b7b075b0a5a075a0527250 box12184_15_gram24_run0_eq (run_from_eq row12184Orientation.signs 32 25 0x649886a784a78496a8b5a6758571745187b064b0867087308130713085b751b7b07560b454a37083b0738073607240b14351725187b064b051702170873071305310a3b751b7b075b1837083b0738073607240b154a1725187b0b375b175a175b075a1837083b073437187b07130531086b9 box12184_15_gram24_run32_eq (box12184_15_gram24_run64_eq))

def box12184_15_gram24 : Tree 12 := .close 89 0x649886a784a78496a8b5a6758571745187b064b0867087308130713085b751b7b07560b454a37083b0738073607240b14351725187b064b051702170873071305310a3b751b7b075b1837083b0738073607240b154a1725187b0b375b175a175b075a1837083b073437187b07130531086b9a3b751b7b9a7b075b1837083807387b081b02170b375b183b073b3a5b175725181a05310b1a5a17551705120217072baa075a250a0b7b075b0a5a075a0527250
private theorem box12184_15_gram24_checked : box12184_15_gram24.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box12184_15_gram24_run (by decide +kernel)

def box12184_15_gram22 : Tree 12 := .split 5 0xa183b073817021707130 0 5 (142265425513499) box12184_15_gram23 box12184_15_gram24
private theorem box12184_15_gram22_checked : box12184_15_gram22.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram20_right = true :=
  Tree.checkToFrom_split_eq box12184_15_gram22_run box12184_15_gram22_left_eq box12184_15_gram22_right_eq box12184_15_gram23_checked box12184_15_gram24_checked

def box12184_15_gram20 : Tree 12 := .split 0 0x0 0 7 (77740127095028) box12184_15_gram21 box12184_15_gram22
theorem box12184_15_gram20_checked : box12184_15_gram20.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box12184_15_gram20_run box12184_15_gram20_left_eq box12184_15_gram20_right_eq box12184_15_gram21_checked box12184_15_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
