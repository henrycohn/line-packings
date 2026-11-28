module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

/-! # Gram checks for row 17503 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_4_gram1168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1110_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_4_gram1168_run0 : Option (Grid 11) := box17503_4_gram1168_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1168_run0_eq : (box17503_4_gram1110_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_4_gram1168_run0 := by decide +kernel

private theorem box17503_4_gram1168_run : box17503_4_gram1110_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_4_gram1168_run0 :=
  box17503_4_gram1168_run0_eq

private def box17503_4_gram1168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1168_run0 0 0 8 10 (-16944069611683) false).map Grid.toRows)
private def box17503_4_gram1168_left : Option (Grid 11) := box17503_4_gram1168_leftRows.map Grid.ofRows
private theorem box17503_4_gram1168_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1168_run0 0 0 8 10 (-16944069611683) false = box17503_4_gram1168_left := by decide +kernel

private def box17503_4_gram1168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1168_run0 0 0 8 10 (-16944069611683) true).map Grid.toRows)
private def box17503_4_gram1168_right : Option (Grid 11) := box17503_4_gram1168_rightRows.map Grid.ofRows
private theorem box17503_4_gram1168_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1168_run0 0 0 8 10 (-16944069611683) true = box17503_4_gram1168_right := by decide +kernel

private theorem box17503_4_gram1169_run : box17503_4_gram1168_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram1168_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram1168_left

private def box17503_4_gram1169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1168_left 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram1169_left : Option (Grid 11) := box17503_4_gram1169_leftRows.map Grid.ofRows
private theorem box17503_4_gram1169_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1168_left 0 0 1 8 (171556306646228) false = box17503_4_gram1169_left := by decide +kernel

private def box17503_4_gram1169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1168_left 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram1169_right : Option (Grid 11) := box17503_4_gram1169_rightRows.map Grid.ofRows
private theorem box17503_4_gram1169_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1168_left 0 0 1 8 (171556306646228) true = box17503_4_gram1169_right := by decide +kernel

private def box17503_4_gram1170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1169_left.bind (run row17503Orientation.signs 8 0x91a451a4918354a151a454a19381a94191a451a49183938151a88031))).map Grid.toRows)
private def box17503_4_gram1170_run0 : Option (Grid 11) := box17503_4_gram1170_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1170_run0_eq : (box17503_4_gram1169_left.bind (run row17503Orientation.signs 8 0x91a451a4918354a151a454a19381a94191a451a49183938151a88031)) = box17503_4_gram1170_run0 := by decide +kernel

private def box17503_4_gram1170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1170_run0.bind (run row17503Orientation.signs 6 0x91a451a4918354a151a454a1))).map Grid.toRows)
private def box17503_4_gram1170_run8 : Option (Grid 11) := box17503_4_gram1170_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1170_run8_eq : (box17503_4_gram1170_run0.bind (run row17503Orientation.signs 6 0x91a451a4918354a151a454a1)) = box17503_4_gram1170_run8 := by decide +kernel

private theorem box17503_4_gram1170_run : box17503_4_gram1169_left.bind (run row17503Orientation.signs 14 0x91a451a4918354a151a454a19381a94191a451a49183938151a88031) = box17503_4_gram1170_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x91a451a4918354a151a454a19381a94191a451a49183938151a88031 box17503_4_gram1170_run0_eq (box17503_4_gram1170_run8_eq)

private def box17503_4_gram1170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1170_run8 0 0 1 10 (183551131428281) false).map Grid.toRows)
private def box17503_4_gram1170_left : Option (Grid 11) := box17503_4_gram1170_leftRows.map Grid.ofRows
private theorem box17503_4_gram1170_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1170_run8 0 0 1 10 (183551131428281) false = box17503_4_gram1170_left := by decide +kernel

private def box17503_4_gram1170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1170_run8 0 0 1 10 (183551131428281) true).map Grid.toRows)
private def box17503_4_gram1170_right : Option (Grid 11) := box17503_4_gram1170_rightRows.map Grid.ofRows
private theorem box17503_4_gram1170_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1170_run8 0 0 1 10 (183551131428281) true = box17503_4_gram1170_right := by decide +kernel

private def box17503_4_gram1171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1170_left.bind (run row17503Orientation.signs 8 0x918393a8a94191a491834381a94184a591a454a19381a371a941))).map Grid.toRows)
private def box17503_4_gram1171_run0 : Option (Grid 11) := box17503_4_gram1171_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1171_run0_eq : (box17503_4_gram1170_left.bind (run row17503Orientation.signs 8 0x918393a8a94191a491834381a94184a591a454a19381a371a941)) = box17503_4_gram1171_run0 := by decide +kernel

private def box17503_4_gram1171_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1171_run0.bind (run row17503Orientation.signs 5 0x918393a8a94191a49183))).map Grid.toRows)
private def box17503_4_gram1171_run8 : Option (Grid 11) := box17503_4_gram1171_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1171_run8_eq : (box17503_4_gram1171_run0.bind (run row17503Orientation.signs 5 0x918393a8a94191a49183)) = box17503_4_gram1171_run8 := by decide +kernel

private theorem box17503_4_gram1171_run : box17503_4_gram1170_left.bind (run row17503Orientation.signs 13 0x918393a8a94191a491834381a94184a591a454a19381a371a941) = box17503_4_gram1171_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x918393a8a94191a491834381a94184a591a454a19381a371a941 box17503_4_gram1171_run0_eq (box17503_4_gram1171_run8_eq)

private def box17503_4_gram1171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1171_run8 0 0 8 10 (-29759997443729) false).map Grid.toRows)
private def box17503_4_gram1171_left : Option (Grid 11) := box17503_4_gram1171_leftRows.map Grid.ofRows
private theorem box17503_4_gram1171_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1171_run8 0 0 8 10 (-29759997443729) false = box17503_4_gram1171_left := by decide +kernel

private def box17503_4_gram1171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1171_run8 0 0 8 10 (-29759997443729) true).map Grid.toRows)
private def box17503_4_gram1171_right : Option (Grid 11) := box17503_4_gram1171_rightRows.map Grid.ofRows
private theorem box17503_4_gram1171_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1171_run8 0 0 8 10 (-29759997443729) true = box17503_4_gram1171_right := by decide +kernel

private def box17503_4_gram1172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1171_left.bind (run row17503Orientation.signs 5 0xa25151a454a151a451a8))).map Grid.toRows)
private def box17503_4_gram1172_run0 : Option (Grid 11) := box17503_4_gram1172_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1172_run0_eq : (box17503_4_gram1171_left.bind (run row17503Orientation.signs 5 0xa25151a454a151a451a8)) = box17503_4_gram1172_run0 := by decide +kernel

private theorem box17503_4_gram1172_run : box17503_4_gram1171_left.bind (run row17503Orientation.signs 5 0xa25151a454a151a451a8) = box17503_4_gram1172_run0 :=
  box17503_4_gram1172_run0_eq

private def box17503_4_gram1172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1172_run0 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram1172_left : Option (Grid 11) := box17503_4_gram1172_leftRows.map Grid.ofRows
private theorem box17503_4_gram1172_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1172_run0 0 0 1 8 (159150930339178) false = box17503_4_gram1172_left := by decide +kernel

private def box17503_4_gram1172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1172_run0 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram1172_right : Option (Grid 11) := box17503_4_gram1172_rightRows.map Grid.ofRows
private theorem box17503_4_gram1172_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1172_run0 0 0 1 8 (159150930339178) true = box17503_4_gram1172_right := by decide +kernel

private def box17503_4_gram1173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1172_left.bind (run row17503Orientation.signs 8 0x409880944093905292312130321032a995a893a8a2859183a943954382a0215093a853a850a891a4a94384a150a140a1a3814381a08190318031))).map Grid.toRows)
private def box17503_4_gram1173_run0 : Option (Grid 11) := box17503_4_gram1173_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1173_run0_eq : (box17503_4_gram1172_left.bind (run row17503Orientation.signs 8 0x409880944093905292312130321032a995a893a8a2859183a943954382a0215093a853a850a891a4a94384a150a140a1a3814381a08190318031)) = box17503_4_gram1173_run0 := by decide +kernel

private def box17503_4_gram1173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1173_run0.bind (run row17503Orientation.signs 8 0x409880944093905292312130321032a995a893a8a2859183a943954382a0215093a853a850a891a4a943))).map Grid.toRows)
private def box17503_4_gram1173_run8 : Option (Grid 11) := box17503_4_gram1173_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1173_run8_eq : (box17503_4_gram1173_run0.bind (run row17503Orientation.signs 8 0x409880944093905292312130321032a995a893a8a2859183a943954382a0215093a853a850a891a4a943)) = box17503_4_gram1173_run8 := by decide +kernel

private def box17503_4_gram1173_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1173_run8.bind (run row17503Orientation.signs 8 0x409880944093905292312130321032a995a893a8a2859183a943))).map Grid.toRows)
private def box17503_4_gram1173_run16 : Option (Grid 11) := box17503_4_gram1173_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1173_run16_eq : (box17503_4_gram1173_run8.bind (run row17503Orientation.signs 8 0x409880944093905292312130321032a995a893a8a2859183a943)) = box17503_4_gram1173_run16 := by decide +kernel

private def box17503_4_gram1173_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1173_run16.bind (run row17503Orientation.signs 5 0x40988094409390529231))).map Grid.toRows)
private def box17503_4_gram1173_run24 : Option (Grid 11) := box17503_4_gram1173_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1173_run24_eq : (box17503_4_gram1173_run16.bind (run row17503Orientation.signs 5 0x40988094409390529231)) = box17503_4_gram1173_run24 := by decide +kernel

private theorem box17503_4_gram1173_run : box17503_4_gram1172_left.bind (run row17503Orientation.signs 29 0x409880944093905292312130321032a995a893a8a2859183a943954382a0215093a853a850a891a4a94384a150a140a1a3814381a08190318031) = box17503_4_gram1173_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x409880944093905292312130321032a995a893a8a2859183a943954382a0215093a853a850a891a4a94384a150a140a1a3814381a08190318031 box17503_4_gram1173_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x409880944093905292312130321032a995a893a8a2859183a943954382a0215093a853a850a891a4a943 box17503_4_gram1173_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x409880944093905292312130321032a995a893a8a2859183a943 box17503_4_gram1173_run16_eq (box17503_4_gram1173_run24_eq)))

def box17503_4_gram1173 : Tree 11 := .close 29 0x409880944093905292312130321032a995a893a8a2859183a943954382a0215093a853a850a891a4a94384a150a140a1a3814381a08190318031
private theorem box17503_4_gram1173_checked : box17503_4_gram1173.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1172_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1173_run (by decide +kernel)

private def box17503_4_gram1174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1172_right.bind (run row17503Orientation.signs 8 0x321032a921a5a28551a4a29354a182a02130321032a993a8a293a9434381a251215093a851a850a8a94384a150a1a3814381a0818031))).map Grid.toRows)
private def box17503_4_gram1174_run0 : Option (Grid 11) := box17503_4_gram1174_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1174_run0_eq : (box17503_4_gram1172_right.bind (run row17503Orientation.signs 8 0x321032a921a5a28551a4a29354a182a02130321032a993a8a293a9434381a251215093a851a850a8a94384a150a1a3814381a0818031)) = box17503_4_gram1174_run0 := by decide +kernel

private def box17503_4_gram1174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1174_run0.bind (run row17503Orientation.signs 8 0x321032a921a5a28551a4a29354a182a02130321032a993a8a293a9434381a251215093a851a8))).map Grid.toRows)
private def box17503_4_gram1174_run8 : Option (Grid 11) := box17503_4_gram1174_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1174_run8_eq : (box17503_4_gram1174_run0.bind (run row17503Orientation.signs 8 0x321032a921a5a28551a4a29354a182a02130321032a993a8a293a9434381a251215093a851a8)) = box17503_4_gram1174_run8 := by decide +kernel

private def box17503_4_gram1174_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1174_run8.bind (run row17503Orientation.signs 8 0x321032a921a5a28551a4a29354a182a02130321032a9))).map Grid.toRows)
private def box17503_4_gram1174_run16 : Option (Grid 11) := box17503_4_gram1174_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1174_run16_eq : (box17503_4_gram1174_run8.bind (run row17503Orientation.signs 8 0x321032a921a5a28551a4a29354a182a02130321032a9)) = box17503_4_gram1174_run16 := by decide +kernel

private def box17503_4_gram1174_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1174_run16.bind (run row17503Orientation.signs 3 0x321032a921a5))).map Grid.toRows)
private def box17503_4_gram1174_run24 : Option (Grid 11) := box17503_4_gram1174_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1174_run24_eq : (box17503_4_gram1174_run16.bind (run row17503Orientation.signs 3 0x321032a921a5)) = box17503_4_gram1174_run24 := by decide +kernel

private theorem box17503_4_gram1174_run : box17503_4_gram1172_right.bind (run row17503Orientation.signs 27 0x321032a921a5a28551a4a29354a182a02130321032a993a8a293a9434381a251215093a851a850a8a94384a150a1a3814381a0818031) = box17503_4_gram1174_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x321032a921a5a28551a4a29354a182a02130321032a993a8a293a9434381a251215093a851a850a8a94384a150a1a3814381a0818031 box17503_4_gram1174_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a921a5a28551a4a29354a182a02130321032a993a8a293a9434381a251215093a851a8 box17503_4_gram1174_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a5a28551a4a29354a182a02130321032a9 box17503_4_gram1174_run16_eq (box17503_4_gram1174_run24_eq)))

def box17503_4_gram1174 : Tree 11 := .close 27 0x321032a921a5a28551a4a29354a182a02130321032a993a8a293a9434381a251215093a851a850a8a94384a150a1a3814381a0818031
private theorem box17503_4_gram1174_checked : box17503_4_gram1174.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1172_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1174_run (by decide +kernel)

def box17503_4_gram1172 : Tree 11 := .split 5 0xa25151a454a151a451a8 1 8 (159150930339178) box17503_4_gram1173 box17503_4_gram1174
private theorem box17503_4_gram1172_checked : box17503_4_gram1172.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1171_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1172_run box17503_4_gram1172_left_eq box17503_4_gram1172_right_eq box17503_4_gram1173_checked box17503_4_gram1174_checked

private def box17503_4_gram1175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1171_right.bind (run row17503Orientation.signs 8 0xa251903193a851a4a94354a193a8a94191a451a4918393a851a8a941))).map Grid.toRows)
private def box17503_4_gram1175_run0 : Option (Grid 11) := box17503_4_gram1175_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1175_run0_eq : (box17503_4_gram1171_right.bind (run row17503Orientation.signs 8 0xa251903193a851a4a94354a193a8a94191a451a4918393a851a8a941)) = box17503_4_gram1175_run0 := by decide +kernel

private def box17503_4_gram1175_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1175_run0.bind (run row17503Orientation.signs 6 0xa251903193a851a4a94354a1))).map Grid.toRows)
private def box17503_4_gram1175_run8 : Option (Grid 11) := box17503_4_gram1175_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1175_run8_eq : (box17503_4_gram1175_run0.bind (run row17503Orientation.signs 6 0xa251903193a851a4a94354a1)) = box17503_4_gram1175_run8 := by decide +kernel

private theorem box17503_4_gram1175_run : box17503_4_gram1171_right.bind (run row17503Orientation.signs 14 0xa251903193a851a4a94354a193a8a94191a451a4918393a851a8a941) = box17503_4_gram1175_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa251903193a851a4a94354a193a8a94191a451a4918393a851a8a941 box17503_4_gram1175_run0_eq (box17503_4_gram1175_run8_eq)

private def box17503_4_gram1175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1175_run8 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram1175_left : Option (Grid 11) := box17503_4_gram1175_leftRows.map Grid.ofRows
private theorem box17503_4_gram1175_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1175_run8 0 0 1 8 (159150930339178) false = box17503_4_gram1175_left := by decide +kernel

private def box17503_4_gram1175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1175_run8 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram1175_right : Option (Grid 11) := box17503_4_gram1175_rightRows.map Grid.ofRows
private theorem box17503_4_gram1175_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1175_run8 0 0 1 8 (159150930339178) true = box17503_4_gram1175_right := by decide +kernel

private def box17503_4_gram1176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1175_left.bind (run row17503Orientation.signs 8 0x905292a882a5a2859285a293954382a093a853a890a850a8a943a3814381a08150818031))).map Grid.toRows)
private def box17503_4_gram1176_run0 : Option (Grid 11) := box17503_4_gram1176_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1176_run0_eq : (box17503_4_gram1175_left.bind (run row17503Orientation.signs 8 0x905292a882a5a2859285a293954382a093a853a890a850a8a943a3814381a08150818031)) = box17503_4_gram1176_run0 := by decide +kernel

private def box17503_4_gram1176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1176_run0.bind (run row17503Orientation.signs 8 0x905292a882a5a2859285a293954382a093a853a8))).map Grid.toRows)
private def box17503_4_gram1176_run8 : Option (Grid 11) := box17503_4_gram1176_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1176_run8_eq : (box17503_4_gram1176_run0.bind (run row17503Orientation.signs 8 0x905292a882a5a2859285a293954382a093a853a8)) = box17503_4_gram1176_run8 := by decide +kernel

private def box17503_4_gram1176_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1176_run8.bind (run row17503Orientation.signs 2 0x905292a8))).map Grid.toRows)
private def box17503_4_gram1176_run16 : Option (Grid 11) := box17503_4_gram1176_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1176_run16_eq : (box17503_4_gram1176_run8.bind (run row17503Orientation.signs 2 0x905292a8)) = box17503_4_gram1176_run16 := by decide +kernel

private theorem box17503_4_gram1176_run : box17503_4_gram1175_left.bind (run row17503Orientation.signs 18 0x905292a882a5a2859285a293954382a093a853a890a850a8a943a3814381a08150818031) = box17503_4_gram1176_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x905292a882a5a2859285a293954382a093a853a890a850a8a943a3814381a08150818031 box17503_4_gram1176_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x905292a882a5a2859285a293954382a093a853a8 box17503_4_gram1176_run8_eq (box17503_4_gram1176_run16_eq))

def box17503_4_gram1176 : Tree 11 := .close 18 0x905292a882a5a2859285a293954382a093a853a890a850a8a943a3814381a08150818031
private theorem box17503_4_gram1176_checked : box17503_4_gram1176.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1175_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1176_run (by decide +kernel)

private def box17503_4_gram1177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1175_right.bind (run row17503Orientation.signs 8 0x80944093905295a892a882a5a285a293a943954354a1438182a093a853a851a850a892a3a94384a140a1a3814381a08150818031))).map Grid.toRows)
private def box17503_4_gram1177_run0 : Option (Grid 11) := box17503_4_gram1177_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1177_run0_eq : (box17503_4_gram1175_right.bind (run row17503Orientation.signs 8 0x80944093905295a892a882a5a285a293a943954354a1438182a093a853a851a850a892a3a94384a140a1a3814381a08150818031)) = box17503_4_gram1177_run0 := by decide +kernel

private def box17503_4_gram1177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1177_run0.bind (run row17503Orientation.signs 8 0x80944093905295a892a882a5a285a293a943954354a1438182a093a853a851a850a892a3))).map Grid.toRows)
private def box17503_4_gram1177_run8 : Option (Grid 11) := box17503_4_gram1177_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1177_run8_eq : (box17503_4_gram1177_run0.bind (run row17503Orientation.signs 8 0x80944093905295a892a882a5a285a293a943954354a1438182a093a853a851a850a892a3)) = box17503_4_gram1177_run8 := by decide +kernel

private def box17503_4_gram1177_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1177_run8.bind (run row17503Orientation.signs 8 0x80944093905295a892a882a5a285a293a9439543))).map Grid.toRows)
private def box17503_4_gram1177_run16 : Option (Grid 11) := box17503_4_gram1177_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1177_run16_eq : (box17503_4_gram1177_run8.bind (run row17503Orientation.signs 8 0x80944093905295a892a882a5a285a293a9439543)) = box17503_4_gram1177_run16 := by decide +kernel

private def box17503_4_gram1177_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1177_run16.bind (run row17503Orientation.signs 2 0x80944093))).map Grid.toRows)
private def box17503_4_gram1177_run24 : Option (Grid 11) := box17503_4_gram1177_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1177_run24_eq : (box17503_4_gram1177_run16.bind (run row17503Orientation.signs 2 0x80944093)) = box17503_4_gram1177_run24 := by decide +kernel

private theorem box17503_4_gram1177_run : box17503_4_gram1175_right.bind (run row17503Orientation.signs 26 0x80944093905295a892a882a5a285a293a943954354a1438182a093a853a851a850a892a3a94384a140a1a3814381a08150818031) = box17503_4_gram1177_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x80944093905295a892a882a5a285a293a943954354a1438182a093a853a851a850a892a3a94384a140a1a3814381a08150818031 box17503_4_gram1177_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x80944093905295a892a882a5a285a293a943954354a1438182a093a853a851a850a892a3 box17503_4_gram1177_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x80944093905295a892a882a5a285a293a9439543 box17503_4_gram1177_run16_eq (box17503_4_gram1177_run24_eq)))

def box17503_4_gram1177 : Tree 11 := .close 26 0x80944093905295a892a882a5a285a293a943954354a1438182a093a853a851a850a892a3a94384a140a1a3814381a08150818031
private theorem box17503_4_gram1177_checked : box17503_4_gram1177.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1175_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1177_run (by decide +kernel)

def box17503_4_gram1175 : Tree 11 := .split 14 0xa251903193a851a4a94354a193a8a94191a451a4918393a851a8a941 1 8 (159150930339178) box17503_4_gram1176 box17503_4_gram1177
private theorem box17503_4_gram1175_checked : box17503_4_gram1175.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1171_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1175_run box17503_4_gram1175_left_eq box17503_4_gram1175_right_eq box17503_4_gram1176_checked box17503_4_gram1177_checked

def box17503_4_gram1171 : Tree 11 := .split 13 0x918393a8a94191a491834381a94184a591a454a19381a371a941 8 10 (-29759997443729) box17503_4_gram1172 box17503_4_gram1175
private theorem box17503_4_gram1171_checked : box17503_4_gram1171.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1170_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1171_run box17503_4_gram1171_left_eq box17503_4_gram1171_right_eq box17503_4_gram1172_checked box17503_4_gram1175_checked

private def box17503_4_gram1178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1170_right.bind (run row17503Orientation.signs 8 0x51a4a94393a887a3a943a941a34193a891a4918354a14381a94193a851a884a591a451a4918354a19381a941a341a031))).map Grid.toRows)
private def box17503_4_gram1178_run0 : Option (Grid 11) := box17503_4_gram1178_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1178_run0_eq : (box17503_4_gram1170_right.bind (run row17503Orientation.signs 8 0x51a4a94393a887a3a943a941a34193a891a4918354a14381a94193a851a884a591a451a4918354a19381a941a341a031)) = box17503_4_gram1178_run0 := by decide +kernel

private def box17503_4_gram1178_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1178_run0.bind (run row17503Orientation.signs 8 0x51a4a94393a887a3a943a941a34193a891a4918354a14381a94193a851a884a5))).map Grid.toRows)
private def box17503_4_gram1178_run8 : Option (Grid 11) := box17503_4_gram1178_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1178_run8_eq : (box17503_4_gram1178_run0.bind (run row17503Orientation.signs 8 0x51a4a94393a887a3a943a941a34193a891a4918354a14381a94193a851a884a5)) = box17503_4_gram1178_run8 := by decide +kernel

private def box17503_4_gram1178_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1178_run8.bind (run row17503Orientation.signs 8 0x51a4a94393a887a3a943a941a34193a8))).map Grid.toRows)
private def box17503_4_gram1178_run16 : Option (Grid 11) := box17503_4_gram1178_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1178_run16_eq : (box17503_4_gram1178_run8.bind (run row17503Orientation.signs 8 0x51a4a94393a887a3a943a941a34193a8)) = box17503_4_gram1178_run16 := by decide +kernel

private theorem box17503_4_gram1178_run : box17503_4_gram1170_right.bind (run row17503Orientation.signs 24 0x51a4a94393a887a3a943a941a34193a891a4918354a14381a94193a851a884a591a451a4918354a19381a941a341a031) = box17503_4_gram1178_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x51a4a94393a887a3a943a941a34193a891a4918354a14381a94193a851a884a591a451a4918354a19381a941a341a031 box17503_4_gram1178_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x51a4a94393a887a3a943a941a34193a891a4918354a14381a94193a851a884a5 box17503_4_gram1178_run8_eq (box17503_4_gram1178_run16_eq))

private def box17503_4_gram1178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1178_run16 0 0 8 10 (-29759997443729) false).map Grid.toRows)
private def box17503_4_gram1178_left : Option (Grid 11) := box17503_4_gram1178_leftRows.map Grid.ofRows
private theorem box17503_4_gram1178_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1178_run16 0 0 8 10 (-29759997443729) false = box17503_4_gram1178_left := by decide +kernel

private def box17503_4_gram1178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1178_run16 0 0 8 10 (-29759997443729) true).map Grid.toRows)
private def box17503_4_gram1178_right : Option (Grid 11) := box17503_4_gram1178_rightRows.map Grid.ofRows
private theorem box17503_4_gram1178_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1178_run16 0 0 8 10 (-29759997443729) true = box17503_4_gram1178_right := by decide +kernel

private def box17503_4_gram1179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1178_left.bind (run row17503Orientation.signs 8 0xa921a2802130321032a82198a09882a5a28591a492a3a293a391a94182a091809130a2859052903182a050a89285a293a251503182a095a893a853a891a451a495a3a94354a1a371a25193a853a851a8718387a1a081))).map Grid.toRows)
private def box17503_4_gram1179_run0 : Option (Grid 11) := box17503_4_gram1179_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1179_run0_eq : (box17503_4_gram1178_left.bind (run row17503Orientation.signs 8 0xa921a2802130321032a82198a09882a5a28591a492a3a293a391a94182a091809130a2859052903182a050a89285a293a251503182a095a893a853a891a451a495a3a94354a1a371a25193a853a851a8718387a1a081)) = box17503_4_gram1179_run0 := by decide +kernel

private def box17503_4_gram1179_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1179_run0.bind (run row17503Orientation.signs 8 0xa921a2802130321032a82198a09882a5a28591a492a3a293a391a94182a091809130a2859052903182a050a89285a293a251503182a095a893a853a891a451a495a3a94354a1))).map Grid.toRows)
private def box17503_4_gram1179_run8 : Option (Grid 11) := box17503_4_gram1179_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1179_run8_eq : (box17503_4_gram1179_run0.bind (run row17503Orientation.signs 8 0xa921a2802130321032a82198a09882a5a28591a492a3a293a391a94182a091809130a2859052903182a050a89285a293a251503182a095a893a853a891a451a495a3a94354a1)) = box17503_4_gram1179_run8 := by decide +kernel

private def box17503_4_gram1179_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1179_run8.bind (run row17503Orientation.signs 8 0xa921a2802130321032a82198a09882a5a28591a492a3a293a391a94182a091809130a2859052903182a050a89285a293a251503182a0))).map Grid.toRows)
private def box17503_4_gram1179_run16 : Option (Grid 11) := box17503_4_gram1179_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1179_run16_eq : (box17503_4_gram1179_run8.bind (run row17503Orientation.signs 8 0xa921a2802130321032a82198a09882a5a28591a492a3a293a391a94182a091809130a2859052903182a050a89285a293a251503182a0)) = box17503_4_gram1179_run16 := by decide +kernel

private def box17503_4_gram1179_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1179_run16.bind (run row17503Orientation.signs 8 0xa921a2802130321032a82198a09882a5a28591a492a3a293a391a94182a091809130a2859052))).map Grid.toRows)
private def box17503_4_gram1179_run24 : Option (Grid 11) := box17503_4_gram1179_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1179_run24_eq : (box17503_4_gram1179_run16.bind (run row17503Orientation.signs 8 0xa921a2802130321032a82198a09882a5a28591a492a3a293a391a94182a091809130a2859052)) = box17503_4_gram1179_run24 := by decide +kernel

private def box17503_4_gram1179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1179_run24.bind (run row17503Orientation.signs 8 0xa921a2802130321032a82198a09882a5a28591a492a3))).map Grid.toRows)
private def box17503_4_gram1179_run32 : Option (Grid 11) := box17503_4_gram1179_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1179_run32_eq : (box17503_4_gram1179_run24.bind (run row17503Orientation.signs 8 0xa921a2802130321032a82198a09882a5a28591a492a3)) = box17503_4_gram1179_run32 := by decide +kernel

private def box17503_4_gram1179_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1179_run32.bind (run row17503Orientation.signs 3 0xa921a2802130))).map Grid.toRows)
private def box17503_4_gram1179_run40 : Option (Grid 11) := box17503_4_gram1179_run40Rows.map Grid.ofRows
private theorem box17503_4_gram1179_run40_eq : (box17503_4_gram1179_run32.bind (run row17503Orientation.signs 3 0xa921a2802130)) = box17503_4_gram1179_run40 := by decide +kernel

private theorem box17503_4_gram1179_run : box17503_4_gram1178_left.bind (run row17503Orientation.signs 43 0xa921a2802130321032a82198a09882a5a28591a492a3a293a391a94182a091809130a2859052903182a050a89285a293a251503182a095a893a853a891a451a495a3a94354a1a371a25193a853a851a8718387a1a081) = box17503_4_gram1179_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0xa921a2802130321032a82198a09882a5a28591a492a3a293a391a94182a091809130a2859052903182a050a89285a293a251503182a095a893a853a891a451a495a3a94354a1a371a25193a853a851a8718387a1a081 box17503_4_gram1179_run0_eq (run_from_eq row17503Orientation.signs 8 27 0xa921a2802130321032a82198a09882a5a28591a492a3a293a391a94182a091809130a2859052903182a050a89285a293a251503182a095a893a853a891a451a495a3a94354a1 box17503_4_gram1179_run8_eq (run_from_eq row17503Orientation.signs 8 19 0xa921a2802130321032a82198a09882a5a28591a492a3a293a391a94182a091809130a2859052903182a050a89285a293a251503182a0 box17503_4_gram1179_run16_eq (run_from_eq row17503Orientation.signs 8 11 0xa921a2802130321032a82198a09882a5a28591a492a3a293a391a94182a091809130a2859052 box17503_4_gram1179_run24_eq (run_from_eq row17503Orientation.signs 8 3 0xa921a2802130321032a82198a09882a5a28591a492a3 box17503_4_gram1179_run32_eq (box17503_4_gram1179_run40_eq)))))

def box17503_4_gram1179 : Tree 11 := .close 43 0xa921a2802130321032a82198a09882a5a28591a492a3a293a391a94182a091809130a2859052903182a050a89285a293a251503182a095a893a853a891a451a495a3a94354a1a371a25193a853a851a8718387a1a081
private theorem box17503_4_gram1179_checked : box17503_4_gram1179.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1178_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1179_run (by decide +kernel)

private def box17503_4_gram1180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1178_right.bind (run row17503Orientation.signs 8 0x84a551a454a1a25151a454a1903193a853a851a8))).map Grid.toRows)
private def box17503_4_gram1180_run0 : Option (Grid 11) := box17503_4_gram1180_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1180_run0_eq : (box17503_4_gram1178_right.bind (run row17503Orientation.signs 8 0x84a551a454a1a25151a454a1903193a853a851a8)) = box17503_4_gram1180_run0 := by decide +kernel

private def box17503_4_gram1180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1180_run0.bind (run row17503Orientation.signs 2 0x84a551a4))).map Grid.toRows)
private def box17503_4_gram1180_run8 : Option (Grid 11) := box17503_4_gram1180_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1180_run8_eq : (box17503_4_gram1180_run0.bind (run row17503Orientation.signs 2 0x84a551a4)) = box17503_4_gram1180_run8 := by decide +kernel

private theorem box17503_4_gram1180_run : box17503_4_gram1178_right.bind (run row17503Orientation.signs 10 0x84a551a454a1a25151a454a1903193a853a851a8) = box17503_4_gram1180_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x84a551a454a1a25151a454a1903193a853a851a8 box17503_4_gram1180_run0_eq (box17503_4_gram1180_run8_eq)

private def box17503_4_gram1180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1180_run8 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram1180_left : Option (Grid 11) := box17503_4_gram1180_leftRows.map Grid.ofRows
private theorem box17503_4_gram1180_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1180_run8 0 0 1 8 (159150930339178) false = box17503_4_gram1180_left := by decide +kernel

private def box17503_4_gram1180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1180_run8 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram1180_right : Option (Grid 11) := box17503_4_gram1180_rightRows.map Grid.ofRows
private theorem box17503_4_gram1180_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1180_run8 0 0 1 8 (159150930339178) true = box17503_4_gram1180_right := by decide +kernel

private def box17503_4_gram1181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1180_left.bind (run row17503Orientation.signs 8 0x40988094409390524381408195a893a850a895a392a3a94384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_4_gram1181_run0 : Option (Grid 11) := box17503_4_gram1181_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1181_run0_eq : (box17503_4_gram1180_left.bind (run row17503Orientation.signs 8 0x40988094409390524381408195a893a850a895a392a3a94384a1a3814381a08150818031)) = box17503_4_gram1181_run0 := by decide +kernel

private def box17503_4_gram1181_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1181_run0.bind (run row17503Orientation.signs 8 0x40988094409390524381408195a893a850a895a3))).map Grid.toRows)
private def box17503_4_gram1181_run8 : Option (Grid 11) := box17503_4_gram1181_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1181_run8_eq : (box17503_4_gram1181_run0.bind (run row17503Orientation.signs 8 0x40988094409390524381408195a893a850a895a3)) = box17503_4_gram1181_run8 := by decide +kernel

private def box17503_4_gram1181_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1181_run8.bind (run row17503Orientation.signs 2 0x40988094))).map Grid.toRows)
private def box17503_4_gram1181_run16 : Option (Grid 11) := box17503_4_gram1181_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1181_run16_eq : (box17503_4_gram1181_run8.bind (run row17503Orientation.signs 2 0x40988094)) = box17503_4_gram1181_run16 := by decide +kernel

private theorem box17503_4_gram1181_run : box17503_4_gram1180_left.bind (run row17503Orientation.signs 18 0x40988094409390524381408195a893a850a895a392a3a94384a1a3814381a08150818031) = box17503_4_gram1181_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x40988094409390524381408195a893a850a895a392a3a94384a1a3814381a08150818031 box17503_4_gram1181_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x40988094409390524381408195a893a850a895a3 box17503_4_gram1181_run8_eq (box17503_4_gram1181_run16_eq))

def box17503_4_gram1181 : Tree 11 := .close 18 0x40988094409390524381408195a893a850a895a392a3a94384a1a3814381a08150818031
private theorem box17503_4_gram1181_checked : box17503_4_gram1181.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1180_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1181_run (by decide +kernel)

private def box17503_4_gram1182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1180_right.bind (run row17503Orientation.signs 8 0x10939052503195a893a851a891a495a392a3a943a38143815081))).map Grid.toRows)
private def box17503_4_gram1182_run0 : Option (Grid 11) := box17503_4_gram1182_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1182_run0_eq : (box17503_4_gram1180_right.bind (run row17503Orientation.signs 8 0x10939052503195a893a851a891a495a392a3a943a38143815081)) = box17503_4_gram1182_run0 := by decide +kernel

private def box17503_4_gram1182_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1182_run0.bind (run row17503Orientation.signs 5 0x10939052503195a893a8))).map Grid.toRows)
private def box17503_4_gram1182_run8 : Option (Grid 11) := box17503_4_gram1182_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1182_run8_eq : (box17503_4_gram1182_run0.bind (run row17503Orientation.signs 5 0x10939052503195a893a8)) = box17503_4_gram1182_run8 := by decide +kernel

private theorem box17503_4_gram1182_run : box17503_4_gram1180_right.bind (run row17503Orientation.signs 13 0x10939052503195a893a851a891a495a392a3a943a38143815081) = box17503_4_gram1182_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x10939052503195a893a851a891a495a392a3a943a38143815081 box17503_4_gram1182_run0_eq (box17503_4_gram1182_run8_eq)

def box17503_4_gram1182 : Tree 11 := .close 13 0x10939052503195a893a851a891a495a392a3a943a38143815081
private theorem box17503_4_gram1182_checked : box17503_4_gram1182.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1180_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1182_run (by decide +kernel)

def box17503_4_gram1180 : Tree 11 := .split 10 0x84a551a454a1a25151a454a1903193a853a851a8 1 8 (159150930339178) box17503_4_gram1181 box17503_4_gram1182
private theorem box17503_4_gram1180_checked : box17503_4_gram1180.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1178_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1180_run box17503_4_gram1180_left_eq box17503_4_gram1180_right_eq box17503_4_gram1181_checked box17503_4_gram1182_checked

def box17503_4_gram1178 : Tree 11 := .split 24 0x51a4a94393a887a3a943a941a34193a891a4918354a14381a94193a851a884a591a451a4918354a19381a941a341a031 8 10 (-29759997443729) box17503_4_gram1179 box17503_4_gram1180
private theorem box17503_4_gram1178_checked : box17503_4_gram1178.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1170_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1178_run box17503_4_gram1178_left_eq box17503_4_gram1178_right_eq box17503_4_gram1179_checked box17503_4_gram1180_checked

def box17503_4_gram1170 : Tree 11 := .split 14 0x91a451a4918354a151a454a19381a94191a451a49183938151a88031 1 10 (183551131428281) box17503_4_gram1171 box17503_4_gram1178
private theorem box17503_4_gram1170_checked : box17503_4_gram1170.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1169_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1170_run box17503_4_gram1170_left_eq box17503_4_gram1170_right_eq box17503_4_gram1171_checked box17503_4_gram1178_checked

private def box17503_4_gram1183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1169_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a191a851a8a0818031))).map Grid.toRows)
private def box17503_4_gram1183_run0 : Option (Grid 11) := box17503_4_gram1183_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1183_run0_eq : (box17503_4_gram1169_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a191a851a8a0818031)) = box17503_4_gram1183_run0 := by decide +kernel

private theorem box17503_4_gram1183_run : box17503_4_gram1169_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a191a851a8a0818031) = box17503_4_gram1183_run0 :=
  box17503_4_gram1183_run0_eq

private def box17503_4_gram1183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1183_run0 0 0 1 10 (183551131428281) false).map Grid.toRows)
private def box17503_4_gram1183_left : Option (Grid 11) := box17503_4_gram1183_leftRows.map Grid.ofRows
private theorem box17503_4_gram1183_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1183_run0 0 0 1 10 (183551131428281) false = box17503_4_gram1183_left := by decide +kernel

private def box17503_4_gram1183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1183_run0 0 0 1 10 (183551131428281) true).map Grid.toRows)
private def box17503_4_gram1183_right : Option (Grid 11) := box17503_4_gram1183_rightRows.map Grid.ofRows
private theorem box17503_4_gram1183_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1183_run0 0 0 1 10 (183551131428281) true = box17503_4_gram1183_right := by decide +kernel

private def box17503_4_gram1184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1183_left.bind (run row17503Orientation.signs 8 0x91a49183a94193a891a49183a94193a891a49183a94193a891a49183954354a15081a94193a891a451a4918354a1a94193a891a451a4918354a1a94193a853a891a451a454a14381a941a31051a884a591a451a454a1a941a031))).map Grid.toRows)
private def box17503_4_gram1184_run0 : Option (Grid 11) := box17503_4_gram1184_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1184_run0_eq : (box17503_4_gram1183_left.bind (run row17503Orientation.signs 8 0x91a49183a94193a891a49183a94193a891a49183a94193a891a49183954354a15081a94193a891a451a4918354a1a94193a891a451a4918354a1a94193a853a891a451a454a14381a941a31051a884a591a451a454a1a941a031)) = box17503_4_gram1184_run0 := by decide +kernel

private def box17503_4_gram1184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1184_run0.bind (run row17503Orientation.signs 8 0x91a49183a94193a891a49183a94193a891a49183a94193a891a49183954354a15081a94193a891a451a4918354a1a94193a891a451a4918354a1a94193a853a891a451a454a14381a941))).map Grid.toRows)
private def box17503_4_gram1184_run8 : Option (Grid 11) := box17503_4_gram1184_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1184_run8_eq : (box17503_4_gram1184_run0.bind (run row17503Orientation.signs 8 0x91a49183a94193a891a49183a94193a891a49183a94193a891a49183954354a15081a94193a891a451a4918354a1a94193a891a451a4918354a1a94193a853a891a451a454a14381a941)) = box17503_4_gram1184_run8 := by decide +kernel

private def box17503_4_gram1184_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1184_run8.bind (run row17503Orientation.signs 8 0x91a49183a94193a891a49183a94193a891a49183a94193a891a49183954354a15081a94193a891a451a4918354a1a94193a891a451a4918354a1))).map Grid.toRows)
private def box17503_4_gram1184_run16 : Option (Grid 11) := box17503_4_gram1184_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1184_run16_eq : (box17503_4_gram1184_run8.bind (run row17503Orientation.signs 8 0x91a49183a94193a891a49183a94193a891a49183a94193a891a49183954354a15081a94193a891a451a4918354a1a94193a891a451a4918354a1)) = box17503_4_gram1184_run16 := by decide +kernel

private def box17503_4_gram1184_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1184_run16.bind (run row17503Orientation.signs 8 0x91a49183a94193a891a49183a94193a891a49183a94193a891a49183954354a15081a94193a891a451a4))).map Grid.toRows)
private def box17503_4_gram1184_run24 : Option (Grid 11) := box17503_4_gram1184_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1184_run24_eq : (box17503_4_gram1184_run16.bind (run row17503Orientation.signs 8 0x91a49183a94193a891a49183a94193a891a49183a94193a891a49183954354a15081a94193a891a451a4)) = box17503_4_gram1184_run24 := by decide +kernel

private def box17503_4_gram1184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1184_run24.bind (run row17503Orientation.signs 8 0x91a49183a94193a891a49183a94193a891a49183a94193a891a4))).map Grid.toRows)
private def box17503_4_gram1184_run32 : Option (Grid 11) := box17503_4_gram1184_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1184_run32_eq : (box17503_4_gram1184_run24.bind (run row17503Orientation.signs 8 0x91a49183a94193a891a49183a94193a891a49183a94193a891a4)) = box17503_4_gram1184_run32 := by decide +kernel

private def box17503_4_gram1184_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1184_run32.bind (run row17503Orientation.signs 5 0x91a49183a94193a891a4))).map Grid.toRows)
private def box17503_4_gram1184_run40 : Option (Grid 11) := box17503_4_gram1184_run40Rows.map Grid.ofRows
private theorem box17503_4_gram1184_run40_eq : (box17503_4_gram1184_run32.bind (run row17503Orientation.signs 5 0x91a49183a94193a891a4)) = box17503_4_gram1184_run40 := by decide +kernel

private theorem box17503_4_gram1184_run : box17503_4_gram1183_left.bind (run row17503Orientation.signs 45 0x91a49183a94193a891a49183a94193a891a49183a94193a891a49183954354a15081a94193a891a451a4918354a1a94193a891a451a4918354a1a94193a853a891a451a454a14381a941a31051a884a591a451a454a1a941a031) = box17503_4_gram1184_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x91a49183a94193a891a49183a94193a891a49183a94193a891a49183954354a15081a94193a891a451a4918354a1a94193a891a451a4918354a1a94193a853a891a451a454a14381a941a31051a884a591a451a454a1a941a031 box17503_4_gram1184_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x91a49183a94193a891a49183a94193a891a49183a94193a891a49183954354a15081a94193a891a451a4918354a1a94193a891a451a4918354a1a94193a853a891a451a454a14381a941 box17503_4_gram1184_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x91a49183a94193a891a49183a94193a891a49183a94193a891a49183954354a15081a94193a891a451a4918354a1a94193a891a451a4918354a1 box17503_4_gram1184_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x91a49183a94193a891a49183a94193a891a49183a94193a891a49183954354a15081a94193a891a451a4 box17503_4_gram1184_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x91a49183a94193a891a49183a94193a891a49183a94193a891a4 box17503_4_gram1184_run32_eq (box17503_4_gram1184_run40_eq)))))

private def box17503_4_gram1184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1184_run40 0 0 8 10 (-29759997443729) false).map Grid.toRows)
private def box17503_4_gram1184_left : Option (Grid 11) := box17503_4_gram1184_leftRows.map Grid.ofRows
private theorem box17503_4_gram1184_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1184_run40 0 0 8 10 (-29759997443729) false = box17503_4_gram1184_left := by decide +kernel

private def box17503_4_gram1184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1184_run40 0 0 8 10 (-29759997443729) true).map Grid.toRows)
private def box17503_4_gram1184_right : Option (Grid 11) := box17503_4_gram1184_rightRows.map Grid.ofRows
private theorem box17503_4_gram1184_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1184_run40 0 0 8 10 (-29759997443729) true = box17503_4_gram1184_right := by decide +kernel

private def box17503_4_gram1185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1184_left.bind (run row17503Orientation.signs 8 0xa291a251a941923091302130321093a892a832a882a521a5829591a4a2939052a251a94190319130321095a893a891a451a492a3905254a192a1a251a94190312150a31095a893a891a851a850a8a081a941))).map Grid.toRows)
private def box17503_4_gram1185_run0 : Option (Grid 11) := box17503_4_gram1185_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1185_run0_eq : (box17503_4_gram1184_left.bind (run row17503Orientation.signs 8 0xa291a251a941923091302130321093a892a832a882a521a5829591a4a2939052a251a94190319130321095a893a891a451a492a3905254a192a1a251a94190312150a31095a893a891a851a850a8a081a941)) = box17503_4_gram1185_run0 := by decide +kernel

private def box17503_4_gram1185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1185_run0.bind (run row17503Orientation.signs 8 0xa291a251a941923091302130321093a892a832a882a521a5829591a4a2939052a251a94190319130321095a893a891a451a492a3905254a192a1a251a94190312150))).map Grid.toRows)
private def box17503_4_gram1185_run8 : Option (Grid 11) := box17503_4_gram1185_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1185_run8_eq : (box17503_4_gram1185_run0.bind (run row17503Orientation.signs 8 0xa291a251a941923091302130321093a892a832a882a521a5829591a4a2939052a251a94190319130321095a893a891a451a492a3905254a192a1a251a94190312150)) = box17503_4_gram1185_run8 := by decide +kernel

private def box17503_4_gram1185_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1185_run8.bind (run row17503Orientation.signs 8 0xa291a251a941923091302130321093a892a832a882a521a5829591a4a2939052a251a94190319130321095a893a891a451a4))).map Grid.toRows)
private def box17503_4_gram1185_run16 : Option (Grid 11) := box17503_4_gram1185_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1185_run16_eq : (box17503_4_gram1185_run8.bind (run row17503Orientation.signs 8 0xa291a251a941923091302130321093a892a832a882a521a5829591a4a2939052a251a94190319130321095a893a891a451a4)) = box17503_4_gram1185_run16 := by decide +kernel

private def box17503_4_gram1185_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1185_run16.bind (run row17503Orientation.signs 8 0xa291a251a941923091302130321093a892a832a882a521a5829591a4a2939052a251))).map Grid.toRows)
private def box17503_4_gram1185_run24 : Option (Grid 11) := box17503_4_gram1185_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1185_run24_eq : (box17503_4_gram1185_run16.bind (run row17503Orientation.signs 8 0xa291a251a941923091302130321093a892a832a882a521a5829591a4a2939052a251)) = box17503_4_gram1185_run24 := by decide +kernel

private def box17503_4_gram1185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1185_run24.bind (run row17503Orientation.signs 8 0xa291a251a941923091302130321093a892a8))).map Grid.toRows)
private def box17503_4_gram1185_run32 : Option (Grid 11) := box17503_4_gram1185_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1185_run32_eq : (box17503_4_gram1185_run24.bind (run row17503Orientation.signs 8 0xa291a251a941923091302130321093a892a8)) = box17503_4_gram1185_run32 := by decide +kernel

private def box17503_4_gram1185_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1185_run32.bind (run row17503Orientation.signs 1 0xa291))).map Grid.toRows)
private def box17503_4_gram1185_run40 : Option (Grid 11) := box17503_4_gram1185_run40Rows.map Grid.ofRows
private theorem box17503_4_gram1185_run40_eq : (box17503_4_gram1185_run32.bind (run row17503Orientation.signs 1 0xa291)) = box17503_4_gram1185_run40 := by decide +kernel

private theorem box17503_4_gram1185_run : box17503_4_gram1184_left.bind (run row17503Orientation.signs 41 0xa291a251a941923091302130321093a892a832a882a521a5829591a4a2939052a251a94190319130321095a893a891a451a492a3905254a192a1a251a94190312150a31095a893a891a851a850a8a081a941) = box17503_4_gram1185_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0xa291a251a941923091302130321093a892a832a882a521a5829591a4a2939052a251a94190319130321095a893a891a451a492a3905254a192a1a251a94190312150a31095a893a891a851a850a8a081a941 box17503_4_gram1185_run0_eq (run_from_eq row17503Orientation.signs 8 25 0xa291a251a941923091302130321093a892a832a882a521a5829591a4a2939052a251a94190319130321095a893a891a451a492a3905254a192a1a251a94190312150 box17503_4_gram1185_run8_eq (run_from_eq row17503Orientation.signs 8 17 0xa291a251a941923091302130321093a892a832a882a521a5829591a4a2939052a251a94190319130321095a893a891a451a4 box17503_4_gram1185_run16_eq (run_from_eq row17503Orientation.signs 8 9 0xa291a251a941923091302130321093a892a832a882a521a5829591a4a2939052a251 box17503_4_gram1185_run24_eq (run_from_eq row17503Orientation.signs 8 1 0xa291a251a941923091302130321093a892a8 box17503_4_gram1185_run32_eq (box17503_4_gram1185_run40_eq)))))

def box17503_4_gram1185 : Tree 11 := .close 41 0xa291a251a941923091302130321093a892a832a882a521a5829591a4a2939052a251a94190319130321095a893a891a451a492a3905254a192a1a251a94190312150a31095a893a891a851a850a8a081a941
private theorem box17503_4_gram1185_checked : box17503_4_gram1185.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1184_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1185_run (by decide +kernel)

private def box17503_4_gram1186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1184_right.bind (run row17503Orientation.signs 8 0x104343929251425132902150913095204310321042985098409884a582959285905254a190315031215095a893a892a882a591a492a35081a251a9419541215051a4918354a140a1503193a853a851a8))).map Grid.toRows)
private def box17503_4_gram1186_run0 : Option (Grid 11) := box17503_4_gram1186_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1186_run0_eq : (box17503_4_gram1184_right.bind (run row17503Orientation.signs 8 0x104343929251425132902150913095204310321042985098409884a582959285905254a190315031215095a893a892a882a591a492a35081a251a9419541215051a4918354a140a1503193a853a851a8)) = box17503_4_gram1186_run0 := by decide +kernel

private def box17503_4_gram1186_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1186_run0.bind (run row17503Orientation.signs 8 0x104343929251425132902150913095204310321042985098409884a582959285905254a190315031215095a893a892a882a591a492a35081a251a94195412150))).map Grid.toRows)
private def box17503_4_gram1186_run8 : Option (Grid 11) := box17503_4_gram1186_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1186_run8_eq : (box17503_4_gram1186_run0.bind (run row17503Orientation.signs 8 0x104343929251425132902150913095204310321042985098409884a582959285905254a190315031215095a893a892a882a591a492a35081a251a94195412150)) = box17503_4_gram1186_run8 := by decide +kernel

private def box17503_4_gram1186_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1186_run8.bind (run row17503Orientation.signs 8 0x104343929251425132902150913095204310321042985098409884a582959285905254a190315031215095a893a892a8))).map Grid.toRows)
private def box17503_4_gram1186_run16 : Option (Grid 11) := box17503_4_gram1186_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1186_run16_eq : (box17503_4_gram1186_run8.bind (run row17503Orientation.signs 8 0x104343929251425132902150913095204310321042985098409884a582959285905254a190315031215095a893a892a8)) = box17503_4_gram1186_run16 := by decide +kernel

private def box17503_4_gram1186_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1186_run16.bind (run row17503Orientation.signs 8 0x104343929251425132902150913095204310321042985098409884a582959285))).map Grid.toRows)
private def box17503_4_gram1186_run24 : Option (Grid 11) := box17503_4_gram1186_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1186_run24_eq : (box17503_4_gram1186_run16.bind (run row17503Orientation.signs 8 0x104343929251425132902150913095204310321042985098409884a582959285)) = box17503_4_gram1186_run24 := by decide +kernel

private def box17503_4_gram1186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1186_run24.bind (run row17503Orientation.signs 8 0x10434392925142513290215091309520))).map Grid.toRows)
private def box17503_4_gram1186_run32 : Option (Grid 11) := box17503_4_gram1186_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1186_run32_eq : (box17503_4_gram1186_run24.bind (run row17503Orientation.signs 8 0x10434392925142513290215091309520)) = box17503_4_gram1186_run32 := by decide +kernel

private theorem box17503_4_gram1186_run : box17503_4_gram1184_right.bind (run row17503Orientation.signs 40 0x104343929251425132902150913095204310321042985098409884a582959285905254a190315031215095a893a892a882a591a492a35081a251a9419541215051a4918354a140a1503193a853a851a8) = box17503_4_gram1186_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x104343929251425132902150913095204310321042985098409884a582959285905254a190315031215095a893a892a882a591a492a35081a251a9419541215051a4918354a140a1503193a853a851a8 box17503_4_gram1186_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x104343929251425132902150913095204310321042985098409884a582959285905254a190315031215095a893a892a882a591a492a35081a251a94195412150 box17503_4_gram1186_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x104343929251425132902150913095204310321042985098409884a582959285905254a190315031215095a893a892a8 box17503_4_gram1186_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x104343929251425132902150913095204310321042985098409884a582959285 box17503_4_gram1186_run24_eq (box17503_4_gram1186_run32_eq))))

def box17503_4_gram1186 : Tree 11 := .close 40 0x104343929251425132902150913095204310321042985098409884a582959285905254a190315031215095a893a892a882a591a492a35081a251a9419541215051a4918354a140a1503193a853a851a8
private theorem box17503_4_gram1186_checked : box17503_4_gram1186.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1184_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1186_run (by decide +kernel)

def box17503_4_gram1184 : Tree 11 := .split 45 0x91a49183a94193a891a49183a94193a891a49183a94193a891a49183954354a15081a94193a891a451a4918354a1a94193a891a451a4918354a1a94193a853a891a451a454a14381a941a31051a884a591a451a454a1a941a031 8 10 (-29759997443729) box17503_4_gram1185 box17503_4_gram1186
private theorem box17503_4_gram1184_checked : box17503_4_gram1184.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1183_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1184_run box17503_4_gram1184_left_eq box17503_4_gram1184_right_eq box17503_4_gram1185_checked box17503_4_gram1186_checked

private def box17503_4_gram1187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1183_right.bind (run row17503Orientation.signs 3 0x108551a454a1))).map Grid.toRows)
private def box17503_4_gram1187_run0 : Option (Grid 11) := box17503_4_gram1187_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1187_run0_eq : (box17503_4_gram1183_right.bind (run row17503Orientation.signs 3 0x108551a454a1)) = box17503_4_gram1187_run0 := by decide +kernel

private theorem box17503_4_gram1187_run : box17503_4_gram1183_right.bind (run row17503Orientation.signs 3 0x108551a454a1) = box17503_4_gram1187_run0 :=
  box17503_4_gram1187_run0_eq

def box17503_4_gram1187 : Tree 11 := .close 3 0x108551a454a1
private theorem box17503_4_gram1187_checked : box17503_4_gram1187.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1183_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1187_run (by decide +kernel)

def box17503_4_gram1183 : Tree 11 := .split 8 0x51a454a151a454a191a851a8a0818031 1 10 (183551131428281) box17503_4_gram1184 box17503_4_gram1187
private theorem box17503_4_gram1183_checked : box17503_4_gram1183.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1169_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1183_run box17503_4_gram1183_left_eq box17503_4_gram1183_right_eq box17503_4_gram1184_checked box17503_4_gram1187_checked

def box17503_4_gram1169 : Tree 11 := .split 0 0x0 1 8 (171556306646228) box17503_4_gram1170 box17503_4_gram1183
private theorem box17503_4_gram1169_checked : box17503_4_gram1169.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1168_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1169_run box17503_4_gram1169_left_eq box17503_4_gram1169_right_eq box17503_4_gram1170_checked box17503_4_gram1183_checked

private def box17503_4_gram1188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1168_right.bind (run row17503Orientation.signs 7 0x84a554a151a454a151a453a851a8))).map Grid.toRows)
private def box17503_4_gram1188_run0 : Option (Grid 11) := box17503_4_gram1188_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1188_run0_eq : (box17503_4_gram1168_right.bind (run row17503Orientation.signs 7 0x84a554a151a454a151a453a851a8)) = box17503_4_gram1188_run0 := by decide +kernel

private theorem box17503_4_gram1188_run : box17503_4_gram1168_right.bind (run row17503Orientation.signs 7 0x84a554a151a454a151a453a851a8) = box17503_4_gram1188_run0 :=
  box17503_4_gram1188_run0_eq

private def box17503_4_gram1188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1188_run0 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram1188_left : Option (Grid 11) := box17503_4_gram1188_leftRows.map Grid.ofRows
private theorem box17503_4_gram1188_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1188_run0 0 0 1 8 (171556306646228) false = box17503_4_gram1188_left := by decide +kernel

private def box17503_4_gram1188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1188_run0 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram1188_right : Option (Grid 11) := box17503_4_gram1188_rightRows.map Grid.ofRows
private theorem box17503_4_gram1188_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1188_run0 0 0 1 8 (171556306646228) true = box17503_4_gram1188_right := by decide +kernel

private def box17503_4_gram1189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1188_left.bind (run row17503Orientation.signs 7 0x91a4a9419183938191a443818031))).map Grid.toRows)
private def box17503_4_gram1189_run0 : Option (Grid 11) := box17503_4_gram1189_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1189_run0_eq : (box17503_4_gram1188_left.bind (run row17503Orientation.signs 7 0x91a4a9419183938191a443818031)) = box17503_4_gram1189_run0 := by decide +kernel

private theorem box17503_4_gram1189_run : box17503_4_gram1188_left.bind (run row17503Orientation.signs 7 0x91a4a9419183938191a443818031) = box17503_4_gram1189_run0 :=
  box17503_4_gram1189_run0_eq

private def box17503_4_gram1189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1189_run0 0 0 1 10 (183551131428281) false).map Grid.toRows)
private def box17503_4_gram1189_left : Option (Grid 11) := box17503_4_gram1189_leftRows.map Grid.ofRows
private theorem box17503_4_gram1189_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1189_run0 0 0 1 10 (183551131428281) false = box17503_4_gram1189_left := by decide +kernel

private def box17503_4_gram1189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1189_run0 0 0 1 10 (183551131428281) true).map Grid.toRows)
private def box17503_4_gram1189_right : Option (Grid 11) := box17503_4_gram1189_rightRows.map Grid.ofRows
private theorem box17503_4_gram1189_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1189_run0 0 0 1 10 (183551131428281) true = box17503_4_gram1189_right := by decide +kernel

private def box17503_4_gram1190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1189_left.bind (run row17503Orientation.signs 5 0xa941918484a1a3719031))).map Grid.toRows)
private def box17503_4_gram1190_run0 : Option (Grid 11) := box17503_4_gram1190_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1190_run0_eq : (box17503_4_gram1189_left.bind (run row17503Orientation.signs 5 0xa941918484a1a3719031)) = box17503_4_gram1190_run0 := by decide +kernel

private theorem box17503_4_gram1190_run : box17503_4_gram1189_left.bind (run row17503Orientation.signs 5 0xa941918484a1a3719031) = box17503_4_gram1190_run0 :=
  box17503_4_gram1190_run0_eq

private def box17503_4_gram1190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1190_run0 0 0 8 10 (-4128141779637) false).map Grid.toRows)
private def box17503_4_gram1190_left : Option (Grid 11) := box17503_4_gram1190_leftRows.map Grid.ofRows
private theorem box17503_4_gram1190_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1190_run0 0 0 8 10 (-4128141779637) false = box17503_4_gram1190_left := by decide +kernel

private def box17503_4_gram1190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1190_run0 0 0 8 10 (-4128141779637) true).map Grid.toRows)
private def box17503_4_gram1190_right : Option (Grid 11) := box17503_4_gram1190_rightRows.map Grid.ofRows
private theorem box17503_4_gram1190_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1190_run0 0 0 8 10 (-4128141779637) true = box17503_4_gram1190_right := by decide +kernel

private def box17503_4_gram1191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1190_left.bind (run row17503Orientation.signs 8 0xa25151a454a151a454a151a493a851a8a285))).map Grid.toRows)
private def box17503_4_gram1191_run0 : Option (Grid 11) := box17503_4_gram1191_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1191_run0_eq : (box17503_4_gram1190_left.bind (run row17503Orientation.signs 8 0xa25151a454a151a454a151a493a851a8a285)) = box17503_4_gram1191_run0 := by decide +kernel

private def box17503_4_gram1191_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1191_run0.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_4_gram1191_run8 : Option (Grid 11) := box17503_4_gram1191_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1191_run8_eq : (box17503_4_gram1191_run0.bind (run row17503Orientation.signs 1 0xa251)) = box17503_4_gram1191_run8 := by decide +kernel

private theorem box17503_4_gram1191_run : box17503_4_gram1190_left.bind (run row17503Orientation.signs 9 0xa25151a454a151a454a151a493a851a8a285) = box17503_4_gram1191_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa25151a454a151a454a151a493a851a8a285 box17503_4_gram1191_run0_eq (box17503_4_gram1191_run8_eq)

private def box17503_4_gram1191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1191_run8 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram1191_left : Option (Grid 11) := box17503_4_gram1191_leftRows.map Grid.ofRows
private theorem box17503_4_gram1191_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1191_run8 0 0 1 8 (159150930339178) false = box17503_4_gram1191_left := by decide +kernel

private def box17503_4_gram1191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1191_run8 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram1191_right : Option (Grid 11) := box17503_4_gram1191_rightRows.map Grid.ofRows
private theorem box17503_4_gram1191_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1191_run8 0 0 1 8 (159150930339178) true = box17503_4_gram1191_right := by decide +kernel

private def box17503_4_gram1192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1191_left.bind (run row17503Orientation.signs 8 0x91323291923193213240213032a932a84298a28592859183954343814081425182a093a853a891a8a94384a1a3814381a0818031))).map Grid.toRows)
private def box17503_4_gram1192_run0 : Option (Grid 11) := box17503_4_gram1192_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1192_run0_eq : (box17503_4_gram1191_left.bind (run row17503Orientation.signs 8 0x91323291923193213240213032a932a84298a28592859183954343814081425182a093a853a891a8a94384a1a3814381a0818031)) = box17503_4_gram1192_run0 := by decide +kernel

private def box17503_4_gram1192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1192_run0.bind (run row17503Orientation.signs 8 0x91323291923193213240213032a932a84298a28592859183954343814081425182a093a8))).map Grid.toRows)
private def box17503_4_gram1192_run8 : Option (Grid 11) := box17503_4_gram1192_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1192_run8_eq : (box17503_4_gram1192_run0.bind (run row17503Orientation.signs 8 0x91323291923193213240213032a932a84298a28592859183954343814081425182a093a8)) = box17503_4_gram1192_run8 := by decide +kernel

private def box17503_4_gram1192_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1192_run8.bind (run row17503Orientation.signs 8 0x91323291923193213240213032a932a84298a285))).map Grid.toRows)
private def box17503_4_gram1192_run16 : Option (Grid 11) := box17503_4_gram1192_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1192_run16_eq : (box17503_4_gram1192_run8.bind (run row17503Orientation.signs 8 0x91323291923193213240213032a932a84298a285)) = box17503_4_gram1192_run16 := by decide +kernel

private def box17503_4_gram1192_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1192_run16.bind (run row17503Orientation.signs 2 0x91323291))).map Grid.toRows)
private def box17503_4_gram1192_run24 : Option (Grid 11) := box17503_4_gram1192_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1192_run24_eq : (box17503_4_gram1192_run16.bind (run row17503Orientation.signs 2 0x91323291)) = box17503_4_gram1192_run24 := by decide +kernel

private theorem box17503_4_gram1192_run : box17503_4_gram1191_left.bind (run row17503Orientation.signs 26 0x91323291923193213240213032a932a84298a28592859183954343814081425182a093a853a891a8a94384a1a3814381a0818031) = box17503_4_gram1192_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x91323291923193213240213032a932a84298a28592859183954343814081425182a093a853a891a8a94384a1a3814381a0818031 box17503_4_gram1192_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x91323291923193213240213032a932a84298a28592859183954343814081425182a093a8 box17503_4_gram1192_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x91323291923193213240213032a932a84298a285 box17503_4_gram1192_run16_eq (box17503_4_gram1192_run24_eq)))

def box17503_4_gram1192 : Tree 11 := .close 26 0x91323291923193213240213032a932a84298a28592859183954343814081425182a093a853a891a8a94384a1a3814381a0818031
private theorem box17503_4_gram1192_checked : box17503_4_gram1192.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1191_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1192_run (by decide +kernel)

private def box17503_4_gram1193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1191_right.bind (run row17503Orientation.signs 8 0x8094409390529285954354a1408182a093a853a851a890a850a8a943a3814381a08150818031))).map Grid.toRows)
private def box17503_4_gram1193_run0 : Option (Grid 11) := box17503_4_gram1193_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1193_run0_eq : (box17503_4_gram1191_right.bind (run row17503Orientation.signs 8 0x8094409390529285954354a1408182a093a853a851a890a850a8a943a3814381a08150818031)) = box17503_4_gram1193_run0 := by decide +kernel

private def box17503_4_gram1193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1193_run0.bind (run row17503Orientation.signs 8 0x8094409390529285954354a1408182a093a853a851a8))).map Grid.toRows)
private def box17503_4_gram1193_run8 : Option (Grid 11) := box17503_4_gram1193_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1193_run8_eq : (box17503_4_gram1193_run0.bind (run row17503Orientation.signs 8 0x8094409390529285954354a1408182a093a853a851a8)) = box17503_4_gram1193_run8 := by decide +kernel

private def box17503_4_gram1193_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1193_run8.bind (run row17503Orientation.signs 3 0x809440939052))).map Grid.toRows)
private def box17503_4_gram1193_run16 : Option (Grid 11) := box17503_4_gram1193_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1193_run16_eq : (box17503_4_gram1193_run8.bind (run row17503Orientation.signs 3 0x809440939052)) = box17503_4_gram1193_run16 := by decide +kernel

private theorem box17503_4_gram1193_run : box17503_4_gram1191_right.bind (run row17503Orientation.signs 19 0x8094409390529285954354a1408182a093a853a851a890a850a8a943a3814381a08150818031) = box17503_4_gram1193_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x8094409390529285954354a1408182a093a853a851a890a850a8a943a3814381a08150818031 box17503_4_gram1193_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x8094409390529285954354a1408182a093a853a851a8 box17503_4_gram1193_run8_eq (box17503_4_gram1193_run16_eq))

def box17503_4_gram1193 : Tree 11 := .close 19 0x8094409390529285954354a1408182a093a853a851a890a850a8a943a3814381a08150818031
private theorem box17503_4_gram1193_checked : box17503_4_gram1193.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1191_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1193_run (by decide +kernel)

def box17503_4_gram1191 : Tree 11 := .split 9 0xa25151a454a151a454a151a493a851a8a285 1 8 (159150930339178) box17503_4_gram1192 box17503_4_gram1193
private theorem box17503_4_gram1191_checked : box17503_4_gram1191.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1190_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1191_run box17503_4_gram1191_left_eq box17503_4_gram1191_right_eq box17503_4_gram1192_checked box17503_4_gram1193_checked

private def box17503_4_gram1194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1190_right.bind (run row17503Orientation.signs 8 0xa2512130328554a182a051a454a1a25151a454a151a454a195a893a853a851a8a285a081))).map Grid.toRows)
private def box17503_4_gram1194_run0 : Option (Grid 11) := box17503_4_gram1194_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1194_run0_eq : (box17503_4_gram1190_right.bind (run row17503Orientation.signs 8 0xa2512130328554a182a051a454a1a25151a454a151a454a195a893a853a851a8a285a081)) = box17503_4_gram1194_run0 := by decide +kernel

private def box17503_4_gram1194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1194_run0.bind (run row17503Orientation.signs 8 0xa2512130328554a182a051a454a1a25151a454a1))).map Grid.toRows)
private def box17503_4_gram1194_run8 : Option (Grid 11) := box17503_4_gram1194_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1194_run8_eq : (box17503_4_gram1194_run0.bind (run row17503Orientation.signs 8 0xa2512130328554a182a051a454a1a25151a454a1)) = box17503_4_gram1194_run8 := by decide +kernel

private def box17503_4_gram1194_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1194_run8.bind (run row17503Orientation.signs 2 0xa2512130))).map Grid.toRows)
private def box17503_4_gram1194_run16 : Option (Grid 11) := box17503_4_gram1194_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1194_run16_eq : (box17503_4_gram1194_run8.bind (run row17503Orientation.signs 2 0xa2512130)) = box17503_4_gram1194_run16 := by decide +kernel

private theorem box17503_4_gram1194_run : box17503_4_gram1190_right.bind (run row17503Orientation.signs 18 0xa2512130328554a182a051a454a1a25151a454a151a454a195a893a853a851a8a285a081) = box17503_4_gram1194_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa2512130328554a182a051a454a1a25151a454a151a454a195a893a853a851a8a285a081 box17503_4_gram1194_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa2512130328554a182a051a454a1a25151a454a1 box17503_4_gram1194_run8_eq (box17503_4_gram1194_run16_eq))

private def box17503_4_gram1194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1194_run16 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram1194_left : Option (Grid 11) := box17503_4_gram1194_leftRows.map Grid.ofRows
private theorem box17503_4_gram1194_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1194_run16 0 0 1 8 (159150930339178) false = box17503_4_gram1194_left := by decide +kernel

private def box17503_4_gram1194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1194_run16 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram1194_right : Option (Grid 11) := box17503_4_gram1194_rightRows.map Grid.ofRows
private theorem box17503_4_gram1194_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1194_run16 0 0 1 8 (159150930339178) true = box17503_4_gram1194_right := by decide +kernel

private def box17503_4_gram1195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1194_left.bind (run row17503Orientation.signs 8 0x4098809440939052958143814051923132a0213093a891a851a890a850a83285a94384a1a3814381a0815081803182a0))).map Grid.toRows)
private def box17503_4_gram1195_run0 : Option (Grid 11) := box17503_4_gram1195_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1195_run0_eq : (box17503_4_gram1194_left.bind (run row17503Orientation.signs 8 0x4098809440939052958143814051923132a0213093a891a851a890a850a83285a94384a1a3814381a0815081803182a0)) = box17503_4_gram1195_run0 := by decide +kernel

private def box17503_4_gram1195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1195_run0.bind (run row17503Orientation.signs 8 0x4098809440939052958143814051923132a0213093a891a851a890a850a83285))).map Grid.toRows)
private def box17503_4_gram1195_run8 : Option (Grid 11) := box17503_4_gram1195_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1195_run8_eq : (box17503_4_gram1195_run0.bind (run row17503Orientation.signs 8 0x4098809440939052958143814051923132a0213093a891a851a890a850a83285)) = box17503_4_gram1195_run8 := by decide +kernel

private def box17503_4_gram1195_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1195_run8.bind (run row17503Orientation.signs 8 0x40988094409390529581438140519231))).map Grid.toRows)
private def box17503_4_gram1195_run16 : Option (Grid 11) := box17503_4_gram1195_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1195_run16_eq : (box17503_4_gram1195_run8.bind (run row17503Orientation.signs 8 0x40988094409390529581438140519231)) = box17503_4_gram1195_run16 := by decide +kernel

private theorem box17503_4_gram1195_run : box17503_4_gram1194_left.bind (run row17503Orientation.signs 24 0x4098809440939052958143814051923132a0213093a891a851a890a850a83285a94384a1a3814381a0815081803182a0) = box17503_4_gram1195_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x4098809440939052958143814051923132a0213093a891a851a890a850a83285a94384a1a3814381a0815081803182a0 box17503_4_gram1195_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x4098809440939052958143814051923132a0213093a891a851a890a850a83285 box17503_4_gram1195_run8_eq (box17503_4_gram1195_run16_eq))

def box17503_4_gram1195 : Tree 11 := .close 24 0x4098809440939052958143814051923132a0213093a891a851a890a850a83285a94384a1a3814381a0815081803182a0
private theorem box17503_4_gram1195_checked : box17503_4_gram1195.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1194_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1195_run (by decide +kernel)

private def box17503_4_gram1196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1194_right.bind (run row17503Orientation.signs 8 0x905290a850a89285a9439543a381538143815081))).map Grid.toRows)
private def box17503_4_gram1196_run0 : Option (Grid 11) := box17503_4_gram1196_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1196_run0_eq : (box17503_4_gram1194_right.bind (run row17503Orientation.signs 8 0x905290a850a89285a9439543a381538143815081)) = box17503_4_gram1196_run0 := by decide +kernel

private def box17503_4_gram1196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1196_run0.bind (run row17503Orientation.signs 2 0x905290a8))).map Grid.toRows)
private def box17503_4_gram1196_run8 : Option (Grid 11) := box17503_4_gram1196_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1196_run8_eq : (box17503_4_gram1196_run0.bind (run row17503Orientation.signs 2 0x905290a8)) = box17503_4_gram1196_run8 := by decide +kernel

private theorem box17503_4_gram1196_run : box17503_4_gram1194_right.bind (run row17503Orientation.signs 10 0x905290a850a89285a9439543a381538143815081) = box17503_4_gram1196_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x905290a850a89285a9439543a381538143815081 box17503_4_gram1196_run0_eq (box17503_4_gram1196_run8_eq)

def box17503_4_gram1196 : Tree 11 := .close 10 0x905290a850a89285a9439543a381538143815081
private theorem box17503_4_gram1196_checked : box17503_4_gram1196.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1194_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1196_run (by decide +kernel)

def box17503_4_gram1194 : Tree 11 := .split 18 0xa2512130328554a182a051a454a1a25151a454a151a454a195a893a853a851a8a285a081 1 8 (159150930339178) box17503_4_gram1195 box17503_4_gram1196
private theorem box17503_4_gram1194_checked : box17503_4_gram1194.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1190_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1194_run box17503_4_gram1194_left_eq box17503_4_gram1194_right_eq box17503_4_gram1195_checked box17503_4_gram1196_checked

def box17503_4_gram1190 : Tree 11 := .split 5 0xa941918484a1a3719031 8 10 (-4128141779637) box17503_4_gram1191 box17503_4_gram1194
private theorem box17503_4_gram1190_checked : box17503_4_gram1190.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1189_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1190_run box17503_4_gram1190_left_eq box17503_4_gram1190_right_eq box17503_4_gram1191_checked box17503_4_gram1194_checked

private def box17503_4_gram1197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1189_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a851a4a941a341a0419031))).map Grid.toRows)
private def box17503_4_gram1197_run0 : Option (Grid 11) := box17503_4_gram1197_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1197_run0_eq : (box17503_4_gram1189_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a851a4a941a341a0419031)) = box17503_4_gram1197_run0 := by decide +kernel

private def box17503_4_gram1197_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1197_run0.bind (run row17503Orientation.signs 2 0x51a454a1))).map Grid.toRows)
private def box17503_4_gram1197_run8 : Option (Grid 11) := box17503_4_gram1197_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1197_run8_eq : (box17503_4_gram1197_run0.bind (run row17503Orientation.signs 2 0x51a454a1)) = box17503_4_gram1197_run8 := by decide +kernel

private theorem box17503_4_gram1197_run : box17503_4_gram1189_right.bind (run row17503Orientation.signs 10 0x51a454a151a454a151a851a4a941a341a0419031) = box17503_4_gram1197_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x51a454a151a454a151a851a4a941a341a0419031 box17503_4_gram1197_run0_eq (box17503_4_gram1197_run8_eq)

private def box17503_4_gram1197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1197_run8 0 0 8 10 (-4128141779637) false).map Grid.toRows)
private def box17503_4_gram1197_left : Option (Grid 11) := box17503_4_gram1197_leftRows.map Grid.ofRows
private theorem box17503_4_gram1197_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1197_run8 0 0 8 10 (-4128141779637) false = box17503_4_gram1197_left := by decide +kernel

private def box17503_4_gram1197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1197_run8 0 0 8 10 (-4128141779637) true).map Grid.toRows)
private def box17503_4_gram1197_right : Option (Grid 11) := box17503_4_gram1197_rightRows.map Grid.ofRows
private theorem box17503_4_gram1197_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1197_run8 0 0 8 10 (-4128141779637) true = box17503_4_gram1197_right := by decide +kernel

private def box17503_4_gram1198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1197_left.bind (run row17503Orientation.signs 8 0x503193a851a4a94354a1a31093a853a851a8a083))).map Grid.toRows)
private def box17503_4_gram1198_run0 : Option (Grid 11) := box17503_4_gram1198_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1198_run0_eq : (box17503_4_gram1197_left.bind (run row17503Orientation.signs 8 0x503193a851a4a94354a1a31093a853a851a8a083)) = box17503_4_gram1198_run0 := by decide +kernel

private def box17503_4_gram1198_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1198_run0.bind (run row17503Orientation.signs 2 0x503193a8))).map Grid.toRows)
private def box17503_4_gram1198_run8 : Option (Grid 11) := box17503_4_gram1198_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1198_run8_eq : (box17503_4_gram1198_run0.bind (run row17503Orientation.signs 2 0x503193a8)) = box17503_4_gram1198_run8 := by decide +kernel

private theorem box17503_4_gram1198_run : box17503_4_gram1197_left.bind (run row17503Orientation.signs 10 0x503193a851a4a94354a1a31093a853a851a8a083) = box17503_4_gram1198_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x503193a851a4a94354a1a31093a853a851a8a083 box17503_4_gram1198_run0_eq (box17503_4_gram1198_run8_eq)

private def box17503_4_gram1198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1198_run8 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram1198_left : Option (Grid 11) := box17503_4_gram1198_leftRows.map Grid.ofRows
private theorem box17503_4_gram1198_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1198_run8 0 0 1 8 (159150930339178) false = box17503_4_gram1198_left := by decide +kernel

private def box17503_4_gram1198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1198_run8 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram1198_right : Option (Grid 11) := box17503_4_gram1198_rightRows.map Grid.ofRows
private theorem box17503_4_gram1198_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1198_run8 0 0 1 8 (159150930339178) true = box17503_4_gram1198_right := by decide +kernel

private def box17503_4_gram1199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1198_left.bind (run row17503Orientation.signs 8 0x905292312130321091a890a850a821a5a293a9439543a3814381a08150818031))).map Grid.toRows)
private def box17503_4_gram1199_run0 : Option (Grid 11) := box17503_4_gram1199_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1199_run0_eq : (box17503_4_gram1198_left.bind (run row17503Orientation.signs 8 0x905292312130321091a890a850a821a5a293a9439543a3814381a08150818031)) = box17503_4_gram1199_run0 := by decide +kernel

private def box17503_4_gram1199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1199_run0.bind (run row17503Orientation.signs 8 0x905292312130321091a890a850a821a5))).map Grid.toRows)
private def box17503_4_gram1199_run8 : Option (Grid 11) := box17503_4_gram1199_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1199_run8_eq : (box17503_4_gram1199_run0.bind (run row17503Orientation.signs 8 0x905292312130321091a890a850a821a5)) = box17503_4_gram1199_run8 := by decide +kernel

private theorem box17503_4_gram1199_run : box17503_4_gram1198_left.bind (run row17503Orientation.signs 16 0x905292312130321091a890a850a821a5a293a9439543a3814381a08150818031) = box17503_4_gram1199_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x905292312130321091a890a850a821a5a293a9439543a3814381a08150818031 box17503_4_gram1199_run0_eq (box17503_4_gram1199_run8_eq)

def box17503_4_gram1199 : Tree 11 := .close 16 0x905292312130321091a890a850a821a5a293a9439543a3814381a08150818031
private theorem box17503_4_gram1199_checked : box17503_4_gram1199.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1198_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1199_run (by decide +kernel)

private def box17503_4_gram1200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1198_right.bind (run row17503Orientation.signs 8 0xa932a2512150321093a851a821a5a293a943a381438150818031))).map Grid.toRows)
private def box17503_4_gram1200_run0 : Option (Grid 11) := box17503_4_gram1200_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1200_run0_eq : (box17503_4_gram1198_right.bind (run row17503Orientation.signs 8 0xa932a2512150321093a851a821a5a293a943a381438150818031)) = box17503_4_gram1200_run0 := by decide +kernel

private def box17503_4_gram1200_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1200_run0.bind (run row17503Orientation.signs 5 0xa932a2512150321093a8))).map Grid.toRows)
private def box17503_4_gram1200_run8 : Option (Grid 11) := box17503_4_gram1200_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1200_run8_eq : (box17503_4_gram1200_run0.bind (run row17503Orientation.signs 5 0xa932a2512150321093a8)) = box17503_4_gram1200_run8 := by decide +kernel

private theorem box17503_4_gram1200_run : box17503_4_gram1198_right.bind (run row17503Orientation.signs 13 0xa932a2512150321093a851a821a5a293a943a381438150818031) = box17503_4_gram1200_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa932a2512150321093a851a821a5a293a943a381438150818031 box17503_4_gram1200_run0_eq (box17503_4_gram1200_run8_eq)

def box17503_4_gram1200 : Tree 11 := .close 13 0xa932a2512150321093a851a821a5a293a943a381438150818031
private theorem box17503_4_gram1200_checked : box17503_4_gram1200.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1198_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1200_run (by decide +kernel)

def box17503_4_gram1198 : Tree 11 := .split 10 0x503193a851a4a94354a1a31093a853a851a8a083 1 8 (159150930339178) box17503_4_gram1199 box17503_4_gram1200
private theorem box17503_4_gram1198_checked : box17503_4_gram1198.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1197_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1198_run box17503_4_gram1198_left_eq box17503_4_gram1198_right_eq box17503_4_gram1199_checked box17503_4_gram1200_checked

private def box17503_4_gram1201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1197_right.bind (run row17503Orientation.signs 8 0x90529541913093a851a890a851a49184a154a943905254a15081a051a341503192a851a884a5928551a4a254a154a943954354a143514251534182a0a31093a851a851a4a154a94354a14351a251a051503195a893a853a851a842a5a2855341))).map Grid.toRows)
private def box17503_4_gram1201_run0 : Option (Grid 11) := box17503_4_gram1201_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1201_run0_eq : (box17503_4_gram1197_right.bind (run row17503Orientation.signs 8 0x90529541913093a851a890a851a49184a154a943905254a15081a051a341503192a851a884a5928551a4a254a154a943954354a143514251534182a0a31093a851a851a4a154a94354a14351a251a051503195a893a853a851a842a5a2855341)) = box17503_4_gram1201_run0 := by decide +kernel

private def box17503_4_gram1201_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1201_run0.bind (run row17503Orientation.signs 8 0x90529541913093a851a890a851a49184a154a943905254a15081a051a341503192a851a884a5928551a4a254a154a943954354a143514251534182a0a31093a851a851a4a154a94354a14351a251a051))).map Grid.toRows)
private def box17503_4_gram1201_run8 : Option (Grid 11) := box17503_4_gram1201_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1201_run8_eq : (box17503_4_gram1201_run0.bind (run row17503Orientation.signs 8 0x90529541913093a851a890a851a49184a154a943905254a15081a051a341503192a851a884a5928551a4a254a154a943954354a143514251534182a0a31093a851a851a4a154a94354a14351a251a051)) = box17503_4_gram1201_run8 := by decide +kernel

private def box17503_4_gram1201_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1201_run8.bind (run row17503Orientation.signs 8 0x90529541913093a851a890a851a49184a154a943905254a15081a051a341503192a851a884a5928551a4a254a154a943954354a143514251534182a0a31093a8))).map Grid.toRows)
private def box17503_4_gram1201_run16 : Option (Grid 11) := box17503_4_gram1201_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1201_run16_eq : (box17503_4_gram1201_run8.bind (run row17503Orientation.signs 8 0x90529541913093a851a890a851a49184a154a943905254a15081a051a341503192a851a884a5928551a4a254a154a943954354a143514251534182a0a31093a8)) = box17503_4_gram1201_run16 := by decide +kernel

private def box17503_4_gram1201_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1201_run16.bind (run row17503Orientation.signs 8 0x90529541913093a851a890a851a49184a154a943905254a15081a051a341503192a851a884a5928551a4a254a154a943))).map Grid.toRows)
private def box17503_4_gram1201_run24 : Option (Grid 11) := box17503_4_gram1201_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1201_run24_eq : (box17503_4_gram1201_run16.bind (run row17503Orientation.signs 8 0x90529541913093a851a890a851a49184a154a943905254a15081a051a341503192a851a884a5928551a4a254a154a943)) = box17503_4_gram1201_run24 := by decide +kernel

private def box17503_4_gram1201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1201_run24.bind (run row17503Orientation.signs 8 0x90529541913093a851a890a851a49184a154a943905254a15081a051a3415031))).map Grid.toRows)
private def box17503_4_gram1201_run32 : Option (Grid 11) := box17503_4_gram1201_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1201_run32_eq : (box17503_4_gram1201_run24.bind (run row17503Orientation.signs 8 0x90529541913093a851a890a851a49184a154a943905254a15081a051a3415031)) = box17503_4_gram1201_run32 := by decide +kernel

private def box17503_4_gram1201_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1201_run32.bind (run row17503Orientation.signs 8 0x90529541913093a851a890a851a49184))).map Grid.toRows)
private def box17503_4_gram1201_run40 : Option (Grid 11) := box17503_4_gram1201_run40Rows.map Grid.ofRows
private theorem box17503_4_gram1201_run40_eq : (box17503_4_gram1201_run32.bind (run row17503Orientation.signs 8 0x90529541913093a851a890a851a49184)) = box17503_4_gram1201_run40 := by decide +kernel

private theorem box17503_4_gram1201_run : box17503_4_gram1197_right.bind (run row17503Orientation.signs 48 0x90529541913093a851a890a851a49184a154a943905254a15081a051a341503192a851a884a5928551a4a254a154a943954354a143514251534182a0a31093a851a851a4a154a94354a14351a251a051503195a893a853a851a842a5a2855341) = box17503_4_gram1201_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x90529541913093a851a890a851a49184a154a943905254a15081a051a341503192a851a884a5928551a4a254a154a943954354a143514251534182a0a31093a851a851a4a154a94354a14351a251a051503195a893a853a851a842a5a2855341 box17503_4_gram1201_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x90529541913093a851a890a851a49184a154a943905254a15081a051a341503192a851a884a5928551a4a254a154a943954354a143514251534182a0a31093a851a851a4a154a94354a14351a251a051 box17503_4_gram1201_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x90529541913093a851a890a851a49184a154a943905254a15081a051a341503192a851a884a5928551a4a254a154a943954354a143514251534182a0a31093a8 box17503_4_gram1201_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x90529541913093a851a890a851a49184a154a943905254a15081a051a341503192a851a884a5928551a4a254a154a943 box17503_4_gram1201_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x90529541913093a851a890a851a49184a154a943905254a15081a051a3415031 box17503_4_gram1201_run32_eq (box17503_4_gram1201_run40_eq)))))

def box17503_4_gram1201 : Tree 11 := .close 48 0x90529541913093a851a890a851a49184a154a943905254a15081a051a341503192a851a884a5928551a4a254a154a943954354a143514251534182a0a31093a851a851a4a154a94354a14351a251a051503195a893a853a851a842a5a2855341
private theorem box17503_4_gram1201_checked : box17503_4_gram1201.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1197_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1201_run (by decide +kernel)

def box17503_4_gram1197 : Tree 11 := .split 10 0x51a454a151a454a151a851a4a941a341a0419031 8 10 (-4128141779637) box17503_4_gram1198 box17503_4_gram1201
private theorem box17503_4_gram1197_checked : box17503_4_gram1197.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1189_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1197_run box17503_4_gram1197_left_eq box17503_4_gram1197_right_eq box17503_4_gram1198_checked box17503_4_gram1201_checked

def box17503_4_gram1189 : Tree 11 := .split 7 0x91a4a9419183938191a443818031 1 10 (183551131428281) box17503_4_gram1190 box17503_4_gram1197
private theorem box17503_4_gram1189_checked : box17503_4_gram1189.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1188_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1189_run box17503_4_gram1189_left_eq box17503_4_gram1189_right_eq box17503_4_gram1190_checked box17503_4_gram1197_checked

private def box17503_4_gram1202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1188_right.bind (run row17503Orientation.signs 8 0x51a4918354a193a8a941a34191a451a44381a94184a591a4918354a19381a94151a891838031))).map Grid.toRows)
private def box17503_4_gram1202_run0 : Option (Grid 11) := box17503_4_gram1202_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1202_run0_eq : (box17503_4_gram1188_right.bind (run row17503Orientation.signs 8 0x51a4918354a193a8a941a34191a451a44381a94184a591a4918354a19381a94151a891838031)) = box17503_4_gram1202_run0 := by decide +kernel

private def box17503_4_gram1202_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1202_run0.bind (run row17503Orientation.signs 8 0x51a4918354a193a8a941a34191a451a44381a94184a5))).map Grid.toRows)
private def box17503_4_gram1202_run8 : Option (Grid 11) := box17503_4_gram1202_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1202_run8_eq : (box17503_4_gram1202_run0.bind (run row17503Orientation.signs 8 0x51a4918354a193a8a941a34191a451a44381a94184a5)) = box17503_4_gram1202_run8 := by decide +kernel

private def box17503_4_gram1202_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1202_run8.bind (run row17503Orientation.signs 3 0x51a4918354a1))).map Grid.toRows)
private def box17503_4_gram1202_run16 : Option (Grid 11) := box17503_4_gram1202_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1202_run16_eq : (box17503_4_gram1202_run8.bind (run row17503Orientation.signs 3 0x51a4918354a1)) = box17503_4_gram1202_run16 := by decide +kernel

private theorem box17503_4_gram1202_run : box17503_4_gram1188_right.bind (run row17503Orientation.signs 19 0x51a4918354a193a8a941a34191a451a44381a94184a591a4918354a19381a94151a891838031) = box17503_4_gram1202_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x51a4918354a193a8a941a34191a451a44381a94184a591a4918354a19381a94151a891838031 box17503_4_gram1202_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x51a4918354a193a8a941a34191a451a44381a94184a5 box17503_4_gram1202_run8_eq (box17503_4_gram1202_run16_eq))

private def box17503_4_gram1202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1202_run16 0 0 1 10 (183551131428281) false).map Grid.toRows)
private def box17503_4_gram1202_left : Option (Grid 11) := box17503_4_gram1202_leftRows.map Grid.ofRows
private theorem box17503_4_gram1202_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1202_run16 0 0 1 10 (183551131428281) false = box17503_4_gram1202_left := by decide +kernel

private def box17503_4_gram1202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1202_run16 0 0 1 10 (183551131428281) true).map Grid.toRows)
private def box17503_4_gram1202_right : Option (Grid 11) := box17503_4_gram1202_rightRows.map Grid.ofRows
private theorem box17503_4_gram1202_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1202_run16 0 0 1 10 (183551131428281) true = box17503_4_gram1202_right := by decide +kernel

private def box17503_4_gram1203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1202_left.bind (run row17503Orientation.signs 8 0x80944093905250a140a14351a05195415341a0418490913043104098905254a1405195419031503193a892a884a582a591a451a492a3918354a15081a251a941215093a891a451a4918354a15081a941503193a851a891a451a454a1a941))).map Grid.toRows)
private def box17503_4_gram1203_run0 : Option (Grid 11) := box17503_4_gram1203_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1203_run0_eq : (box17503_4_gram1202_left.bind (run row17503Orientation.signs 8 0x80944093905250a140a14351a05195415341a0418490913043104098905254a1405195419031503193a892a884a582a591a451a492a3918354a15081a251a941215093a891a451a4918354a15081a941503193a851a891a451a454a1a941)) = box17503_4_gram1203_run0 := by decide +kernel

private def box17503_4_gram1203_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1203_run0.bind (run row17503Orientation.signs 8 0x80944093905250a140a14351a05195415341a0418490913043104098905254a1405195419031503193a892a884a582a591a451a492a3918354a15081a251a941215093a891a451a4918354a15081))).map Grid.toRows)
private def box17503_4_gram1203_run8 : Option (Grid 11) := box17503_4_gram1203_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1203_run8_eq : (box17503_4_gram1203_run0.bind (run row17503Orientation.signs 8 0x80944093905250a140a14351a05195415341a0418490913043104098905254a1405195419031503193a892a884a582a591a451a492a3918354a15081a251a941215093a891a451a4918354a15081)) = box17503_4_gram1203_run8 := by decide +kernel

private def box17503_4_gram1203_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1203_run8.bind (run row17503Orientation.signs 8 0x80944093905250a140a14351a05195415341a0418490913043104098905254a1405195419031503193a892a884a582a591a451a492a3918354a15081a251))).map Grid.toRows)
private def box17503_4_gram1203_run16 : Option (Grid 11) := box17503_4_gram1203_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1203_run16_eq : (box17503_4_gram1203_run8.bind (run row17503Orientation.signs 8 0x80944093905250a140a14351a05195415341a0418490913043104098905254a1405195419031503193a892a884a582a591a451a492a3918354a15081a251)) = box17503_4_gram1203_run16 := by decide +kernel

private def box17503_4_gram1203_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1203_run16.bind (run row17503Orientation.signs 8 0x80944093905250a140a14351a05195415341a0418490913043104098905254a1405195419031503193a892a884a5))).map Grid.toRows)
private def box17503_4_gram1203_run24 : Option (Grid 11) := box17503_4_gram1203_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1203_run24_eq : (box17503_4_gram1203_run16.bind (run row17503Orientation.signs 8 0x80944093905250a140a14351a05195415341a0418490913043104098905254a1405195419031503193a892a884a5)) = box17503_4_gram1203_run24 := by decide +kernel

private def box17503_4_gram1203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1203_run24.bind (run row17503Orientation.signs 8 0x80944093905250a140a14351a05195415341a04184909130431040989052))).map Grid.toRows)
private def box17503_4_gram1203_run32 : Option (Grid 11) := box17503_4_gram1203_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1203_run32_eq : (box17503_4_gram1203_run24.bind (run row17503Orientation.signs 8 0x80944093905250a140a14351a05195415341a04184909130431040989052)) = box17503_4_gram1203_run32 := by decide +kernel

private def box17503_4_gram1203_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1203_run32.bind (run row17503Orientation.signs 7 0x80944093905250a140a14351a051))).map Grid.toRows)
private def box17503_4_gram1203_run40 : Option (Grid 11) := box17503_4_gram1203_run40Rows.map Grid.ofRows
private theorem box17503_4_gram1203_run40_eq : (box17503_4_gram1203_run32.bind (run row17503Orientation.signs 7 0x80944093905250a140a14351a051)) = box17503_4_gram1203_run40 := by decide +kernel

private theorem box17503_4_gram1203_run : box17503_4_gram1202_left.bind (run row17503Orientation.signs 47 0x80944093905250a140a14351a05195415341a0418490913043104098905254a1405195419031503193a892a884a582a591a451a492a3918354a15081a251a941215093a891a451a4918354a15081a941503193a851a891a451a454a1a941) = box17503_4_gram1203_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x80944093905250a140a14351a05195415341a0418490913043104098905254a1405195419031503193a892a884a582a591a451a492a3918354a15081a251a941215093a891a451a4918354a15081a941503193a851a891a451a454a1a941 box17503_4_gram1203_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x80944093905250a140a14351a05195415341a0418490913043104098905254a1405195419031503193a892a884a582a591a451a492a3918354a15081a251a941215093a891a451a4918354a15081 box17503_4_gram1203_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x80944093905250a140a14351a05195415341a0418490913043104098905254a1405195419031503193a892a884a582a591a451a492a3918354a15081a251 box17503_4_gram1203_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x80944093905250a140a14351a05195415341a0418490913043104098905254a1405195419031503193a892a884a5 box17503_4_gram1203_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x80944093905250a140a14351a05195415341a04184909130431040989052 box17503_4_gram1203_run32_eq (box17503_4_gram1203_run40_eq)))))

def box17503_4_gram1203 : Tree 11 := .close 47 0x80944093905250a140a14351a05195415341a0418490913043104098905254a1405195419031503193a892a884a582a591a451a492a3918354a15081a251a941215093a891a451a4918354a15081a941503193a851a891a451a454a1a941
private theorem box17503_4_gram1203_checked : box17503_4_gram1203.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1202_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1203_run (by decide +kernel)

private def box17503_4_gram1204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1202_right.bind (run row17503Orientation.signs 2 0x108551a4))).map Grid.toRows)
private def box17503_4_gram1204_run0 : Option (Grid 11) := box17503_4_gram1204_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1204_run0_eq : (box17503_4_gram1202_right.bind (run row17503Orientation.signs 2 0x108551a4)) = box17503_4_gram1204_run0 := by decide +kernel

private theorem box17503_4_gram1204_run : box17503_4_gram1202_right.bind (run row17503Orientation.signs 2 0x108551a4) = box17503_4_gram1204_run0 :=
  box17503_4_gram1204_run0_eq

def box17503_4_gram1204 : Tree 11 := .close 2 0x108551a4
private theorem box17503_4_gram1204_checked : box17503_4_gram1204.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1202_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1204_run (by decide +kernel)

def box17503_4_gram1202 : Tree 11 := .split 19 0x51a4918354a193a8a941a34191a451a44381a94184a591a4918354a19381a94151a891838031 1 10 (183551131428281) box17503_4_gram1203 box17503_4_gram1204
private theorem box17503_4_gram1202_checked : box17503_4_gram1202.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1188_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1202_run box17503_4_gram1202_left_eq box17503_4_gram1202_right_eq box17503_4_gram1203_checked box17503_4_gram1204_checked

def box17503_4_gram1188 : Tree 11 := .split 7 0x84a554a151a454a151a453a851a8 1 8 (171556306646228) box17503_4_gram1189 box17503_4_gram1202
private theorem box17503_4_gram1188_checked : box17503_4_gram1188.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1168_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1188_run box17503_4_gram1188_left_eq box17503_4_gram1188_right_eq box17503_4_gram1189_checked box17503_4_gram1202_checked

def box17503_4_gram1168 : Tree 11 := .split 1 0xa041 8 10 (-16944069611683) box17503_4_gram1169 box17503_4_gram1188
theorem box17503_4_gram1168_checked : box17503_4_gram1168.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1110_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1168_run box17503_4_gram1168_left_eq box17503_4_gram1168_right_eq box17503_4_gram1169_checked box17503_4_gram1188_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
