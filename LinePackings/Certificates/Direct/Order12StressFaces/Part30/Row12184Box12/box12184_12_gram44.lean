module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box12.Bounds

/-! # Gram checks for row 12184 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12184_12_gram44_run : box12184_12_gram43_left.bind (run row12184Orientation.signs 0 0x0) = box12184_12_gram43_left :=
  run_from_zero row12184Orientation.signs 0 box12184_12_gram43_left

private def box12184_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram43_left 0 0 0 5 (140339654262071) false).map Grid.toRows)
private def box12184_12_gram44_left : Option (Grid 12) := box12184_12_gram44_leftRows.map Grid.ofRows
private theorem box12184_12_gram44_left_eq : splitChild? row12184Orientation.signs box12184_12_gram43_left 0 0 0 5 (140339654262071) false = box12184_12_gram44_left := by decide +kernel

private def box12184_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram43_left 0 0 0 5 (140339654262071) true).map Grid.toRows)
private def box12184_12_gram44_right : Option (Grid 12) := box12184_12_gram44_rightRows.map Grid.ofRows
private theorem box12184_12_gram44_right_eq : splitChild? row12184Orientation.signs box12184_12_gram43_left 0 0 0 5 (140339654262071) true = box12184_12_gram44_right := by decide +kernel

private def box12184_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram44_left.bind (run row12184Orientation.signs 4 0x5310512021707250))).map Grid.toRows)
private def box12184_12_gram45_run0 : Option (Grid 12) := box12184_12_gram45_run0Rows.map Grid.ofRows
private theorem box12184_12_gram45_run0_eq : (box12184_12_gram44_left.bind (run row12184Orientation.signs 4 0x5310512021707250)) = box12184_12_gram45_run0 := by decide +kernel

private theorem box12184_12_gram45_run : box12184_12_gram44_left.bind (run row12184Orientation.signs 4 0x5310512021707250) = box12184_12_gram45_run0 :=
  box12184_12_gram45_run0_eq

private def box12184_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram45_run0 0 0 0 7 (141863825270063) false).map Grid.toRows)
private def box12184_12_gram45_left : Option (Grid 12) := box12184_12_gram45_leftRows.map Grid.ofRows
private theorem box12184_12_gram45_left_eq : splitChild? row12184Orientation.signs box12184_12_gram45_run0 0 0 0 7 (141863825270063) false = box12184_12_gram45_left := by decide +kernel

private def box12184_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram45_run0 0 0 0 7 (141863825270063) true).map Grid.toRows)
private def box12184_12_gram45_right : Option (Grid 12) := box12184_12_gram45_rightRows.map Grid.ofRows
private theorem box12184_12_gram45_right_eq : splitChild? row12184Orientation.signs box12184_12_gram45_run0 0 0 0 7 (141863825270063) true = box12184_12_gram45_right := by decide +kernel

private def box12184_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram45_left.bind (run row12184Orientation.signs 2 0x70535370))).map Grid.toRows)
private def box12184_12_gram46_run0 : Option (Grid 12) := box12184_12_gram46_run0Rows.map Grid.ofRows
private theorem box12184_12_gram46_run0_eq : (box12184_12_gram45_left.bind (run row12184Orientation.signs 2 0x70535370)) = box12184_12_gram46_run0 := by decide +kernel

private theorem box12184_12_gram46_run : box12184_12_gram45_left.bind (run row12184Orientation.signs 2 0x70535370) = box12184_12_gram46_run0 :=
  box12184_12_gram46_run0_eq

def box12184_12_gram46 : Tree 12 := .close 2 0x70535370
private theorem box12184_12_gram46_checked : box12184_12_gram46.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram45_left = true :=
  Tree.checkToFrom_close_eq box12184_12_gram46_run (by decide +kernel)

private def box12184_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram45_right.bind (run row12184Orientation.signs 2 0x70535370))).map Grid.toRows)
private def box12184_12_gram47_run0 : Option (Grid 12) := box12184_12_gram47_run0Rows.map Grid.ofRows
private theorem box12184_12_gram47_run0_eq : (box12184_12_gram45_right.bind (run row12184Orientation.signs 2 0x70535370)) = box12184_12_gram47_run0 := by decide +kernel

private theorem box12184_12_gram47_run : box12184_12_gram45_right.bind (run row12184Orientation.signs 2 0x70535370) = box12184_12_gram47_run0 :=
  box12184_12_gram47_run0_eq

def box12184_12_gram47 : Tree 12 := .close 2 0x70535370
private theorem box12184_12_gram47_checked : box12184_12_gram47.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram45_right = true :=
  Tree.checkToFrom_close_eq box12184_12_gram47_run (by decide +kernel)

def box12184_12_gram45 : Tree 12 := .split 4 0x5310512021707250 0 7 (141863825270063) box12184_12_gram46 box12184_12_gram47
private theorem box12184_12_gram45_checked : box12184_12_gram45.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram44_left = true :=
  Tree.checkToFrom_split_eq box12184_12_gram45_run box12184_12_gram45_left_eq box12184_12_gram45_right_eq box12184_12_gram46_checked box12184_12_gram47_checked

private def box12184_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram44_right.bind (run row12184Orientation.signs 3 0xb0a5a075a052))).map Grid.toRows)
private def box12184_12_gram48_run0 : Option (Grid 12) := box12184_12_gram48_run0Rows.map Grid.ofRows
private theorem box12184_12_gram48_run0_eq : (box12184_12_gram44_right.bind (run row12184Orientation.signs 3 0xb0a5a075a052)) = box12184_12_gram48_run0 := by decide +kernel

private theorem box12184_12_gram48_run : box12184_12_gram44_right.bind (run row12184Orientation.signs 3 0xb0a5a075a052) = box12184_12_gram48_run0 :=
  box12184_12_gram48_run0_eq

private def box12184_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram48_run0 0 0 0 7 (141863825270063) false).map Grid.toRows)
private def box12184_12_gram48_left : Option (Grid 12) := box12184_12_gram48_leftRows.map Grid.ofRows
private theorem box12184_12_gram48_left_eq : splitChild? row12184Orientation.signs box12184_12_gram48_run0 0 0 0 7 (141863825270063) false = box12184_12_gram48_left := by decide +kernel

private def box12184_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram48_run0 0 0 0 7 (141863825270063) true).map Grid.toRows)
private def box12184_12_gram48_right : Option (Grid 12) := box12184_12_gram48_rightRows.map Grid.ofRows
private theorem box12184_12_gram48_right_eq : splitChild? row12184Orientation.signs box12184_12_gram48_run0 0 0 0 7 (141863825270063) true = box12184_12_gram48_right := by decide +kernel

private def box12184_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram48_left.bind (run row12184Orientation.signs 32 0x86b985b7a3b751b7b986b375b07561b487a354a3b18380735073605240b14351725187b086b064b061b02170531086b9a3b751b7b986b375b175b07561b460b454a3b18380735073605240b1435172512170531086b9a3b751b7b986b375b175b07554a3b18350734351725187b0531086b9a3b751b7b986b375b07554a3b1835073435186b0531086b9a3b751b7b986b375b07560b454a3b18380735073605240b1435187b064b02170531086b951b7b986b375b175b075b18380735073725154a140a1437186b074b05310a3b7a1b751b7b375b183b0735073605253702170725053b7b3a7a375b17581735073725187b05370b17021705310b1a5a175b073b3a27251403132a05170a2505120b275b075a0754371217072507130))).map Grid.toRows)
private def box12184_12_gram49_run0 : Option (Grid 12) := box12184_12_gram49_run0Rows.map Grid.ofRows
private theorem box12184_12_gram49_run0_eq : (box12184_12_gram48_left.bind (run row12184Orientation.signs 32 0x86b985b7a3b751b7b986b375b07561b487a354a3b18380735073605240b14351725187b086b064b061b02170531086b9a3b751b7b986b375b175b07561b460b454a3b18380735073605240b1435172512170531086b9a3b751b7b986b375b175b07554a3b18350734351725187b0531086b9a3b751b7b986b375b07554a3b1835073435186b0531086b9a3b751b7b986b375b07560b454a3b18380735073605240b1435187b064b02170531086b951b7b986b375b175b075b18380735073725154a140a1437186b074b05310a3b7a1b751b7b375b183b0735073605253702170725053b7b3a7a375b17581735073725187b05370b17021705310b1a5a175b073b3a27251403132a05170a2505120b275b075a0754371217072507130)) = box12184_12_gram49_run0 := by decide +kernel

private def box12184_12_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram49_run0.bind (run row12184Orientation.signs 32 0x86b985b7a3b751b7b986b375b07561b487a354a3b18380735073605240b14351725187b086b064b061b02170531086b9a3b751b7b986b375b175b07561b460b454a3b18380735073605240b1435172512170531086b9a3b751b7b986b375b175b07554a3b18350734351725187b0531086b9a3b751b7b986b375b07554a3b1835073435186b0531086b9a3b751b7b986b375b07560b454a3b18380735073605240b1435187b064b02170531086b951b7b986b375b175b075b18380735073725154a140a1437186b074b05310a3b7a1b751b7b375b183b07350736052))).map Grid.toRows)
private def box12184_12_gram49_run32 : Option (Grid 12) := box12184_12_gram49_run32Rows.map Grid.ofRows
private theorem box12184_12_gram49_run32_eq : (box12184_12_gram49_run0.bind (run row12184Orientation.signs 32 0x86b985b7a3b751b7b986b375b07561b487a354a3b18380735073605240b14351725187b086b064b061b02170531086b9a3b751b7b986b375b175b07561b460b454a3b18380735073605240b1435172512170531086b9a3b751b7b986b375b175b07554a3b18350734351725187b0531086b9a3b751b7b986b375b07554a3b1835073435186b0531086b9a3b751b7b986b375b07560b454a3b18380735073605240b1435187b064b02170531086b951b7b986b375b175b075b18380735073725154a140a1437186b074b05310a3b7a1b751b7b375b183b07350736052)) = box12184_12_gram49_run32 := by decide +kernel

private def box12184_12_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram49_run32.bind (run row12184Orientation.signs 32 0x86b985b7a3b751b7b986b375b07561b487a354a3b18380735073605240b14351725187b086b064b061b02170531086b9a3b751b7b986b375b175b07561b460b454a3b18380735073605240b1435172512170531086b9a3b751b7b986b375b175b07554a3b18350734351725187b0531086b9a3b751b7b986b375b07554a3b1835073435186b0531086b9a3b751b7b986b375b07560b454a3b1838073))).map Grid.toRows)
private def box12184_12_gram49_run64 : Option (Grid 12) := box12184_12_gram49_run64Rows.map Grid.ofRows
private theorem box12184_12_gram49_run64_eq : (box12184_12_gram49_run32.bind (run row12184Orientation.signs 32 0x86b985b7a3b751b7b986b375b07561b487a354a3b18380735073605240b14351725187b086b064b061b02170531086b9a3b751b7b986b375b175b07561b460b454a3b18380735073605240b1435172512170531086b9a3b751b7b986b375b175b07554a3b18350734351725187b0531086b9a3b751b7b986b375b07554a3b1835073435186b0531086b9a3b751b7b986b375b07560b454a3b1838073)) = box12184_12_gram49_run64 := by decide +kernel

private def box12184_12_gram49_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram49_run64.bind (run row12184Orientation.signs 32 0x86b985b7a3b751b7b986b375b07561b487a354a3b18380735073605240b14351725187b086b064b061b02170531086b9a3b751b7b986b375b175b07561b460b454a3b18380735073605240b1435172512170531086b9a3b751b7b986))).map Grid.toRows)
private def box12184_12_gram49_run96 : Option (Grid 12) := box12184_12_gram49_run96Rows.map Grid.ofRows
private theorem box12184_12_gram49_run96_eq : (box12184_12_gram49_run64.bind (run row12184Orientation.signs 32 0x86b985b7a3b751b7b986b375b07561b487a354a3b18380735073605240b14351725187b086b064b061b02170531086b9a3b751b7b986b375b175b07561b460b454a3b18380735073605240b1435172512170531086b9a3b751b7b986)) = box12184_12_gram49_run96 := by decide +kernel

private def box12184_12_gram49_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram49_run96.bind (run row12184Orientation.signs 14 0x86b985b7a3b751b7b986b375b07561b487a354a3b183807350736052))).map Grid.toRows)
private def box12184_12_gram49_run128 : Option (Grid 12) := box12184_12_gram49_run128Rows.map Grid.ofRows
private theorem box12184_12_gram49_run128_eq : (box12184_12_gram49_run96.bind (run row12184Orientation.signs 14 0x86b985b7a3b751b7b986b375b07561b487a354a3b183807350736052)) = box12184_12_gram49_run128 := by decide +kernel

private theorem box12184_12_gram49_run : box12184_12_gram48_left.bind (run row12184Orientation.signs 142 0x86b985b7a3b751b7b986b375b07561b487a354a3b18380735073605240b14351725187b086b064b061b02170531086b9a3b751b7b986b375b175b07561b460b454a3b18380735073605240b1435172512170531086b9a3b751b7b986b375b175b07554a3b18350734351725187b0531086b9a3b751b7b986b375b07554a3b1835073435186b0531086b9a3b751b7b986b375b07560b454a3b18380735073605240b1435187b064b02170531086b951b7b986b375b175b075b18380735073725154a140a1437186b074b05310a3b7a1b751b7b375b183b0735073605253702170725053b7b3a7a375b17581735073725187b05370b17021705310b1a5a175b073b3a27251403132a05170a2505120b275b075a0754371217072507130) = box12184_12_gram49_run128 :=
  run_from_eq row12184Orientation.signs 32 110 0x86b985b7a3b751b7b986b375b07561b487a354a3b18380735073605240b14351725187b086b064b061b02170531086b9a3b751b7b986b375b175b07561b460b454a3b18380735073605240b1435172512170531086b9a3b751b7b986b375b175b07554a3b18350734351725187b0531086b9a3b751b7b986b375b07554a3b1835073435186b0531086b9a3b751b7b986b375b07560b454a3b18380735073605240b1435187b064b02170531086b951b7b986b375b175b075b18380735073725154a140a1437186b074b05310a3b7a1b751b7b375b183b0735073605253702170725053b7b3a7a375b17581735073725187b05370b17021705310b1a5a175b073b3a27251403132a05170a2505120b275b075a0754371217072507130 box12184_12_gram49_run0_eq (run_from_eq row12184Orientation.signs 32 78 0x86b985b7a3b751b7b986b375b07561b487a354a3b18380735073605240b14351725187b086b064b061b02170531086b9a3b751b7b986b375b175b07561b460b454a3b18380735073605240b1435172512170531086b9a3b751b7b986b375b175b07554a3b18350734351725187b0531086b9a3b751b7b986b375b07554a3b1835073435186b0531086b9a3b751b7b986b375b07560b454a3b18380735073605240b1435187b064b02170531086b951b7b986b375b175b075b18380735073725154a140a1437186b074b05310a3b7a1b751b7b375b183b07350736052 box12184_12_gram49_run32_eq (run_from_eq row12184Orientation.signs 32 46 0x86b985b7a3b751b7b986b375b07561b487a354a3b18380735073605240b14351725187b086b064b061b02170531086b9a3b751b7b986b375b175b07561b460b454a3b18380735073605240b1435172512170531086b9a3b751b7b986b375b175b07554a3b18350734351725187b0531086b9a3b751b7b986b375b07554a3b1835073435186b0531086b9a3b751b7b986b375b07560b454a3b1838073 box12184_12_gram49_run64_eq (run_from_eq row12184Orientation.signs 32 14 0x86b985b7a3b751b7b986b375b07561b487a354a3b18380735073605240b14351725187b086b064b061b02170531086b9a3b751b7b986b375b175b07561b460b454a3b18380735073605240b1435172512170531086b9a3b751b7b986 box12184_12_gram49_run96_eq (box12184_12_gram49_run128_eq))))

private def box12184_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram49_run128 0 0 0 7 (130742704493633) false).map Grid.toRows)
private def box12184_12_gram49_left : Option (Grid 12) := box12184_12_gram49_leftRows.map Grid.ofRows
private theorem box12184_12_gram49_left_eq : splitChild? row12184Orientation.signs box12184_12_gram49_run128 0 0 0 7 (130742704493633) false = box12184_12_gram49_left := by decide +kernel

private def box12184_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram49_run128 0 0 0 7 (130742704493633) true).map Grid.toRows)
private def box12184_12_gram49_right : Option (Grid 12) := box12184_12_gram49_rightRows.map Grid.ofRows
private theorem box12184_12_gram49_right_eq : splitChild? row12184Orientation.signs box12184_12_gram49_run128 0 0 0 7 (130742704493633) true = box12184_12_gram49_right := by decide +kernel

private def box12184_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram49_left.bind (run row12184Orientation.signs 31 0x6430649886a740b68496a67586756475637554a3a65374536372605240b165716071745143517251652187b084b085705370b17061705170217072507130))).map Grid.toRows)
private def box12184_12_gram50_run0 : Option (Grid 12) := box12184_12_gram50_run0Rows.map Grid.ofRows
private theorem box12184_12_gram50_run0_eq : (box12184_12_gram49_left.bind (run row12184Orientation.signs 31 0x6430649886a740b68496a67586756475637554a3a65374536372605240b165716071745143517251652187b084b085705370b17061705170217072507130)) = box12184_12_gram50_run0 := by decide +kernel

private theorem box12184_12_gram50_run : box12184_12_gram49_left.bind (run row12184Orientation.signs 31 0x6430649886a740b68496a67586756475637554a3a65374536372605240b165716071745143517251652187b084b085705370b17061705170217072507130) = box12184_12_gram50_run0 :=
  box12184_12_gram50_run0_eq

def box12184_12_gram50 : Tree 12 := .close 31 0x6430649886a740b68496a67586756475637554a3a65374536372605240b165716071745143517251652187b084b085705370b17061705170217072507130
private theorem box12184_12_gram50_checked : box12184_12_gram50.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram49_left = true :=
  Tree.checkToFrom_close_eq box12184_12_gram50_run (by decide +kernel)

private def box12184_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram49_right.bind (run row12184Orientation.signs 32 0x649886a78496a675a653653287b086b084b064b0b4a032a03270a25072506375b075a075b0735073607240b16071726172516521537061705170217072507130))).map Grid.toRows)
private def box12184_12_gram51_run0 : Option (Grid 12) := box12184_12_gram51_run0Rows.map Grid.ofRows
private theorem box12184_12_gram51_run0_eq : (box12184_12_gram49_right.bind (run row12184Orientation.signs 32 0x649886a78496a675a653653287b086b084b064b0b4a032a03270a25072506375b075a075b0735073607240b16071726172516521537061705170217072507130)) = box12184_12_gram51_run0 := by decide +kernel

private theorem box12184_12_gram51_run : box12184_12_gram49_right.bind (run row12184Orientation.signs 32 0x649886a78496a675a653653287b086b084b064b0b4a032a03270a25072506375b075a075b0735073607240b16071726172516521537061705170217072507130) = box12184_12_gram51_run0 :=
  box12184_12_gram51_run0_eq

def box12184_12_gram51 : Tree 12 := .close 32 0x649886a78496a675a653653287b086b084b064b0b4a032a03270a25072506375b075a075b0735073607240b16071726172516521537061705170217072507130
private theorem box12184_12_gram51_checked : box12184_12_gram51.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram49_right = true :=
  Tree.checkToFrom_close_eq box12184_12_gram51_run (by decide +kernel)

def box12184_12_gram49 : Tree 12 := .split 142 0x86b985b7a3b751b7b986b375b07561b487a354a3b18380735073605240b14351725187b086b064b061b02170531086b9a3b751b7b986b375b175b07561b460b454a3b18380735073605240b1435172512170531086b9a3b751b7b986b375b175b07554a3b18350734351725187b0531086b9a3b751b7b986b375b07554a3b1835073435186b0531086b9a3b751b7b986b375b07560b454a3b18380735073605240b1435187b064b02170531086b951b7b986b375b175b075b18380735073725154a140a1437186b074b05310a3b7a1b751b7b375b183b0735073605253702170725053b7b3a7a375b17581735073725187b05370b17021705310b1a5a175b073b3a27251403132a05170a2505120b275b075a0754371217072507130 0 7 (130742704493633) box12184_12_gram50 box12184_12_gram51
private theorem box12184_12_gram49_checked : box12184_12_gram49.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram48_left = true :=
  Tree.checkToFrom_split_eq box12184_12_gram49_run box12184_12_gram49_left_eq box12184_12_gram49_right_eq box12184_12_gram50_checked box12184_12_gram51_checked

private def box12184_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram48_right.bind (run row12184Orientation.signs 14 0xb265653232a06370a25051205310b0a5a07560755170217072507130))).map Grid.toRows)
private def box12184_12_gram52_run0 : Option (Grid 12) := box12184_12_gram52_run0Rows.map Grid.ofRows
private theorem box12184_12_gram52_run0_eq : (box12184_12_gram48_right.bind (run row12184Orientation.signs 14 0xb265653232a06370a25051205310b0a5a07560755170217072507130)) = box12184_12_gram52_run0 := by decide +kernel

private theorem box12184_12_gram52_run : box12184_12_gram48_right.bind (run row12184Orientation.signs 14 0xb265653232a06370a25051205310b0a5a07560755170217072507130) = box12184_12_gram52_run0 :=
  box12184_12_gram52_run0_eq

private def box12184_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram52_run0 0 0 0 5 (151714803539832) false).map Grid.toRows)
private def box12184_12_gram52_left : Option (Grid 12) := box12184_12_gram52_leftRows.map Grid.ofRows
private theorem box12184_12_gram52_left_eq : splitChild? row12184Orientation.signs box12184_12_gram52_run0 0 0 0 5 (151714803539832) false = box12184_12_gram52_left := by decide +kernel

private def box12184_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram52_run0 0 0 0 5 (151714803539832) true).map Grid.toRows)
private def box12184_12_gram52_right : Option (Grid 12) := box12184_12_gram52_rightRows.map Grid.ofRows
private theorem box12184_12_gram52_right_eq : splitChild? row12184Orientation.signs box12184_12_gram52_run0 0 0 0 5 (151714803539832) true = box12184_12_gram52_right := by decide +kernel

private def box12184_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram52_left.bind (run row12184Orientation.signs 9 0x735053b7b3755073b3a25370a25032505310))).map Grid.toRows)
private def box12184_12_gram53_run0 : Option (Grid 12) := box12184_12_gram53_run0Rows.map Grid.ofRows
private theorem box12184_12_gram53_run0_eq : (box12184_12_gram52_left.bind (run row12184Orientation.signs 9 0x735053b7b3755073b3a25370a25032505310)) = box12184_12_gram53_run0 := by decide +kernel

private theorem box12184_12_gram53_run : box12184_12_gram52_left.bind (run row12184Orientation.signs 9 0x735053b7b3755073b3a25370a25032505310) = box12184_12_gram53_run0 :=
  box12184_12_gram53_run0_eq

def box12184_12_gram53 : Tree 12 := .close 9 0x735053b7b3755073b3a25370a25032505310
private theorem box12184_12_gram53_checked : box12184_12_gram53.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram52_left = true :=
  Tree.checkToFrom_close_eq box12184_12_gram53_run (by decide +kernel)

private def box12184_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram52_right.bind (run row12184Orientation.signs 31 0x86b9b6a7b986a67563756532637587a3b1838173b073653240a187b0a6b086b032a0a130a3b7b37587b3b0736370a25053b7b3a5a375b075a07560525370))).map Grid.toRows)
private def box12184_12_gram54_run0 : Option (Grid 12) := box12184_12_gram54_run0Rows.map Grid.ofRows
private theorem box12184_12_gram54_run0_eq : (box12184_12_gram52_right.bind (run row12184Orientation.signs 31 0x86b9b6a7b986a67563756532637587a3b1838173b073653240a187b0a6b086b032a0a130a3b7b37587b3b0736370a25053b7b3a5a375b075a07560525370)) = box12184_12_gram54_run0 := by decide +kernel

private theorem box12184_12_gram54_run : box12184_12_gram52_right.bind (run row12184Orientation.signs 31 0x86b9b6a7b986a67563756532637587a3b1838173b073653240a187b0a6b086b032a0a130a3b7b37587b3b0736370a25053b7b3a5a375b075a07560525370) = box12184_12_gram54_run0 :=
  box12184_12_gram54_run0_eq

private def box12184_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram54_run0 0 0 0 7 (152984946046492) false).map Grid.toRows)
private def box12184_12_gram54_left : Option (Grid 12) := box12184_12_gram54_leftRows.map Grid.ofRows
private theorem box12184_12_gram54_left_eq : splitChild? row12184Orientation.signs box12184_12_gram54_run0 0 0 0 7 (152984946046492) false = box12184_12_gram54_left := by decide +kernel

private def box12184_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram54_run0 0 0 0 7 (152984946046492) true).map Grid.toRows)
private def box12184_12_gram54_right : Option (Grid 12) := box12184_12_gram54_rightRows.map Grid.ofRows
private theorem box12184_12_gram54_right_eq : splitChild? row12184Orientation.signs box12184_12_gram54_run0 0 0 0 7 (152984946046492) true = box12184_12_gram54_right := by decide +kernel

private def box12184_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram54_left.bind (run row12184Orientation.signs 32 0xa64164b0b4a06498a1b7b6a786a78496a675b1756175607561a4a1838173653240b1a8b087b086b084b064b0b4a032a06375b075a075b0738073a253653240b153703270b170517072507130))).map Grid.toRows)
private def box12184_12_gram55_run0 : Option (Grid 12) := box12184_12_gram55_run0Rows.map Grid.ofRows
private theorem box12184_12_gram55_run0_eq : (box12184_12_gram54_left.bind (run row12184Orientation.signs 32 0xa64164b0b4a06498a1b7b6a786a78496a675b1756175607561a4a1838173653240b1a8b087b086b084b064b0b4a032a06375b075a075b0738073a253653240b153703270b170517072507130)) = box12184_12_gram55_run0 := by decide +kernel

private def box12184_12_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram55_run0.bind (run row12184Orientation.signs 6 0xa64164b0b4a06498a1b7b6a7))).map Grid.toRows)
private def box12184_12_gram55_run32 : Option (Grid 12) := box12184_12_gram55_run32Rows.map Grid.ofRows
private theorem box12184_12_gram55_run32_eq : (box12184_12_gram55_run0.bind (run row12184Orientation.signs 6 0xa64164b0b4a06498a1b7b6a7)) = box12184_12_gram55_run32 := by decide +kernel

private theorem box12184_12_gram55_run : box12184_12_gram54_left.bind (run row12184Orientation.signs 38 0xa64164b0b4a06498a1b7b6a786a78496a675b1756175607561a4a1838173653240b1a8b087b086b084b064b0b4a032a06375b075a075b0738073a253653240b153703270b170517072507130) = box12184_12_gram55_run32 :=
  run_from_eq row12184Orientation.signs 32 6 0xa64164b0b4a06498a1b7b6a786a78496a675b1756175607561a4a1838173653240b1a8b087b086b084b064b0b4a032a06375b075a075b0738073a253653240b153703270b170517072507130 box12184_12_gram55_run0_eq (box12184_12_gram55_run32_eq)

def box12184_12_gram55 : Tree 12 := .close 38 0xa64164b0b4a06498a1b7b6a786a78496a675b1756175607561a4a1838173653240b1a8b087b086b084b064b0b4a032a06375b075a075b0738073a253653240b153703270b170517072507130
private theorem box12184_12_gram55_checked : box12184_12_gram55.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram54_left = true :=
  Tree.checkToFrom_close_eq box12184_12_gram55_run (by decide +kernel)

private def box12184_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram54_right.bind (run row12184Orientation.signs 32 0xa16464b061b0b4a06498a1b7b6a78496a67561a4b173b073653240b186b084b064b0b4a032a0b17086b9b6a7b986a675b3756375b075a0756075b0738073a253653240b186b053703270b17072507130))).map Grid.toRows)
private def box12184_12_gram56_run0 : Option (Grid 12) := box12184_12_gram56_run0Rows.map Grid.ofRows
private theorem box12184_12_gram56_run0_eq : (box12184_12_gram54_right.bind (run row12184Orientation.signs 32 0xa16464b061b0b4a06498a1b7b6a78496a67561a4b173b073653240b186b084b064b0b4a032a0b17086b9b6a7b986a675b3756375b075a0756075b0738073a253653240b186b053703270b17072507130)) = box12184_12_gram56_run0 := by decide +kernel

private def box12184_12_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram56_run0.bind (run row12184Orientation.signs 8 0xa16464b061b0b4a06498a1b7b6a78496))).map Grid.toRows)
private def box12184_12_gram56_run32 : Option (Grid 12) := box12184_12_gram56_run32Rows.map Grid.ofRows
private theorem box12184_12_gram56_run32_eq : (box12184_12_gram56_run0.bind (run row12184Orientation.signs 8 0xa16464b061b0b4a06498a1b7b6a78496)) = box12184_12_gram56_run32 := by decide +kernel

private theorem box12184_12_gram56_run : box12184_12_gram54_right.bind (run row12184Orientation.signs 40 0xa16464b061b0b4a06498a1b7b6a78496a67561a4b173b073653240b186b084b064b0b4a032a0b17086b9b6a7b986a675b3756375b075a0756075b0738073a253653240b186b053703270b17072507130) = box12184_12_gram56_run32 :=
  run_from_eq row12184Orientation.signs 32 8 0xa16464b061b0b4a06498a1b7b6a78496a67561a4b173b073653240b186b084b064b0b4a032a0b17086b9b6a7b986a675b3756375b075a0756075b0738073a253653240b186b053703270b17072507130 box12184_12_gram56_run0_eq (box12184_12_gram56_run32_eq)

def box12184_12_gram56 : Tree 12 := .close 40 0xa16464b061b0b4a06498a1b7b6a78496a67561a4b173b073653240b186b084b064b0b4a032a0b17086b9b6a7b986a675b3756375b075a0756075b0738073a253653240b186b053703270b17072507130
private theorem box12184_12_gram56_checked : box12184_12_gram56.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram54_right = true :=
  Tree.checkToFrom_close_eq box12184_12_gram56_run (by decide +kernel)

def box12184_12_gram54 : Tree 12 := .split 31 0x86b9b6a7b986a67563756532637587a3b1838173b073653240a187b0a6b086b032a0a130a3b7b37587b3b0736370a25053b7b3a5a375b075a07560525370 0 7 (152984946046492) box12184_12_gram55 box12184_12_gram56
private theorem box12184_12_gram54_checked : box12184_12_gram54.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram52_right = true :=
  Tree.checkToFrom_split_eq box12184_12_gram54_run box12184_12_gram54_left_eq box12184_12_gram54_right_eq box12184_12_gram55_checked box12184_12_gram56_checked

def box12184_12_gram52 : Tree 12 := .split 14 0xb265653232a06370a25051205310b0a5a07560755170217072507130 0 5 (151714803539832) box12184_12_gram53 box12184_12_gram54
private theorem box12184_12_gram52_checked : box12184_12_gram52.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram48_right = true :=
  Tree.checkToFrom_split_eq box12184_12_gram52_run box12184_12_gram52_left_eq box12184_12_gram52_right_eq box12184_12_gram53_checked box12184_12_gram54_checked

def box12184_12_gram48 : Tree 12 := .split 3 0xb0a5a075a052 0 7 (141863825270063) box12184_12_gram49 box12184_12_gram52
private theorem box12184_12_gram48_checked : box12184_12_gram48.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram44_right = true :=
  Tree.checkToFrom_split_eq box12184_12_gram48_run box12184_12_gram48_left_eq box12184_12_gram48_right_eq box12184_12_gram49_checked box12184_12_gram52_checked

def box12184_12_gram44 : Tree 12 := .split 0 0x0 0 5 (140339654262071) box12184_12_gram45 box12184_12_gram48
theorem box12184_12_gram44_checked : box12184_12_gram44.checkToFrom row12184Orientation.signs (fun _ => false) box12184_12_gram43_left = true :=
  Tree.checkToFrom_split_eq box12184_12_gram44_run box12184_12_gram44_left_eq box12184_12_gram44_right_eq box12184_12_gram45_checked box12184_12_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
