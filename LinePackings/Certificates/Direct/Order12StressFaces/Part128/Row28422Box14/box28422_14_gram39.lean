module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box14.Bounds

/-! # Gram checks for row 28422 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box28422_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram38_left.bind (run row28422Orientation.signs 1 0x42a7))).map Grid.toRows)
private def box28422_14_gram39_run0 : Option (Grid 12) := box28422_14_gram39_run0Rows.map Grid.ofRows
private theorem box28422_14_gram39_run0_eq : (box28422_14_gram38_left.bind (run row28422Orientation.signs 1 0x42a7)) = box28422_14_gram39_run0 := by decide +kernel

private theorem box28422_14_gram39_run : box28422_14_gram38_left.bind (run row28422Orientation.signs 1 0x42a7) = box28422_14_gram39_run0 :=
  box28422_14_gram39_run0_eq

private def box28422_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram39_run0 0 0 0 7 (186760539307031) false).map Grid.toRows)
private def box28422_14_gram39_left : Option (Grid 12) := box28422_14_gram39_leftRows.map Grid.ofRows
private theorem box28422_14_gram39_left_eq : splitChild? row28422Orientation.signs box28422_14_gram39_run0 0 0 0 7 (186760539307031) false = box28422_14_gram39_left := by decide +kernel

private def box28422_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram39_run0 0 0 0 7 (186760539307031) true).map Grid.toRows)
private def box28422_14_gram39_right : Option (Grid 12) := box28422_14_gram39_rightRows.map Grid.ofRows
private theorem box28422_14_gram39_right_eq : splitChild? row28422Orientation.signs box28422_14_gram39_run0 0 0 0 7 (186760539307031) true = box28422_14_gram39_right := by decide +kernel

private def box28422_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram39_left.bind (run row28422Orientation.signs 8 0xa097a940a097a940a097a094a9749740))).map Grid.toRows)
private def box28422_14_gram40_run0 : Option (Grid 12) := box28422_14_gram40_run0Rows.map Grid.ofRows
private theorem box28422_14_gram40_run0_eq : (box28422_14_gram39_left.bind (run row28422Orientation.signs 8 0xa097a940a097a940a097a094a9749740)) = box28422_14_gram40_run0 := by decide +kernel

private theorem box28422_14_gram40_run : box28422_14_gram39_left.bind (run row28422Orientation.signs 8 0xa097a940a097a940a097a094a9749740) = box28422_14_gram40_run0 :=
  box28422_14_gram40_run0_eq

private def box28422_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram40_run0 0 0 4 7 (-96485009565134) false).map Grid.toRows)
private def box28422_14_gram40_left : Option (Grid 12) := box28422_14_gram40_leftRows.map Grid.ofRows
private theorem box28422_14_gram40_left_eq : splitChild? row28422Orientation.signs box28422_14_gram40_run0 0 0 4 7 (-96485009565134) false = box28422_14_gram40_left := by decide +kernel

private def box28422_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram40_run0 0 0 4 7 (-96485009565134) true).map Grid.toRows)
private def box28422_14_gram40_right : Option (Grid 12) := box28422_14_gram40_rightRows.map Grid.ofRows
private theorem box28422_14_gram40_right_eq : splitChild? row28422Orientation.signs box28422_14_gram40_run0 0 0 4 7 (-96485009565134) true = box28422_14_gram40_right := by decide +kernel

private def box28422_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram40_left.bind (run row28422Orientation.signs 30 0xa940a34063a9a697a097b0627632619063a9a697a940762060a9a697a0976072a940a0977692a091a940a097a174a190719092703270a94097407340))).map Grid.toRows)
private def box28422_14_gram41_run0 : Option (Grid 12) := box28422_14_gram41_run0Rows.map Grid.ofRows
private theorem box28422_14_gram41_run0_eq : (box28422_14_gram40_left.bind (run row28422Orientation.signs 30 0xa940a34063a9a697a097b0627632619063a9a697a940762060a9a697a0976072a940a0977692a091a940a097a174a190719092703270a94097407340)) = box28422_14_gram41_run0 := by decide +kernel

private theorem box28422_14_gram41_run : box28422_14_gram40_left.bind (run row28422Orientation.signs 30 0xa940a34063a9a697a097b0627632619063a9a697a940762060a9a697a0976072a940a0977692a091a940a097a174a190719092703270a94097407340) = box28422_14_gram41_run0 :=
  box28422_14_gram41_run0_eq

private def box28422_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram41_run0 0 0 0 7 (175476098089294) false).map Grid.toRows)
private def box28422_14_gram41_left : Option (Grid 12) := box28422_14_gram41_leftRows.map Grid.ofRows
private theorem box28422_14_gram41_left_eq : splitChild? row28422Orientation.signs box28422_14_gram41_run0 0 0 0 7 (175476098089294) false = box28422_14_gram41_left := by decide +kernel

private def box28422_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram41_run0 0 0 0 7 (175476098089294) true).map Grid.toRows)
private def box28422_14_gram41_right : Option (Grid 12) := box28422_14_gram41_rightRows.map Grid.ofRows
private theorem box28422_14_gram41_right_eq : splitChild? row28422Orientation.signs box28422_14_gram41_run0 0 0 0 7 (175476098089294) true = box28422_14_gram41_right := by decide +kernel

private def box28422_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram41_left.bind (run row28422Orientation.signs 31 0x951050a9a09795b665a353915091b97195b6b796b1a595a365a350a37632b9a0ba90a690a940a34063a9a697a097b08760727632b7817190327097407340))).map Grid.toRows)
private def box28422_14_gram42_run0 : Option (Grid 12) := box28422_14_gram42_run0Rows.map Grid.ofRows
private theorem box28422_14_gram42_run0_eq : (box28422_14_gram41_left.bind (run row28422Orientation.signs 31 0x951050a9a09795b665a353915091b97195b6b796b1a595a365a350a37632b9a0ba90a690a940a34063a9a697a097b08760727632b7817190327097407340)) = box28422_14_gram42_run0 := by decide +kernel

private theorem box28422_14_gram42_run : box28422_14_gram41_left.bind (run row28422Orientation.signs 31 0x951050a9a09795b665a353915091b97195b6b796b1a595a365a350a37632b9a0ba90a690a940a34063a9a697a097b08760727632b7817190327097407340) = box28422_14_gram42_run0 :=
  box28422_14_gram42_run0_eq

def box28422_14_gram42 : Tree 12 := .close 31 0x951050a9a09795b665a353915091b97195b6b796b1a595a365a350a37632b9a0ba90a690a940a34063a9a697a097b08760727632b7817190327097407340
private theorem box28422_14_gram42_checked : box28422_14_gram42.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram41_left = true :=
  Tree.checkToFrom_close_eq box28422_14_gram42_run (by decide +kernel)

private def box28422_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram41_right.bind (run row28422Orientation.signs 32 0xb197b1a5ba95a195ba75b97575a497b175915491b781951050a995b6b1a565a3a6535061b9a0ba90a690a94063a96197a097a6536072b0627632b061a940a34063a96197a0976097b16565a360727632a690a940a34063a9a6976197a097607276327190327097407340))).map Grid.toRows)
private def box28422_14_gram43_run0 : Option (Grid 12) := box28422_14_gram43_run0Rows.map Grid.ofRows
private theorem box28422_14_gram43_run0_eq : (box28422_14_gram41_right.bind (run row28422Orientation.signs 32 0xb197b1a5ba95a195ba75b97575a497b175915491b781951050a995b6b1a565a3a6535061b9a0ba90a690a94063a96197a097a6536072b0627632b061a940a34063a96197a0976097b16565a360727632a690a940a34063a9a6976197a097607276327190327097407340)) = box28422_14_gram43_run0 := by decide +kernel

private def box28422_14_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram43_run0.bind (run row28422Orientation.signs 21 0xb197b1a5ba95a195ba75b97575a497b175915491b781951050a995b6b1a565a3a6535061b9a0ba90a690))).map Grid.toRows)
private def box28422_14_gram43_run32 : Option (Grid 12) := box28422_14_gram43_run32Rows.map Grid.ofRows
private theorem box28422_14_gram43_run32_eq : (box28422_14_gram43_run0.bind (run row28422Orientation.signs 21 0xb197b1a5ba95a195ba75b97575a497b175915491b781951050a995b6b1a565a3a6535061b9a0ba90a690)) = box28422_14_gram43_run32 := by decide +kernel

private theorem box28422_14_gram43_run : box28422_14_gram41_right.bind (run row28422Orientation.signs 53 0xb197b1a5ba95a195ba75b97575a497b175915491b781951050a995b6b1a565a3a6535061b9a0ba90a690a94063a96197a097a6536072b0627632b061a940a34063a96197a0976097b16565a360727632a690a940a34063a9a6976197a097607276327190327097407340) = box28422_14_gram43_run32 :=
  run_from_eq row28422Orientation.signs 32 21 0xb197b1a5ba95a195ba75b97575a497b175915491b781951050a995b6b1a565a3a6535061b9a0ba90a690a94063a96197a097a6536072b0627632b061a940a34063a96197a0976097b16565a360727632a690a940a34063a9a6976197a097607276327190327097407340 box28422_14_gram43_run0_eq (box28422_14_gram43_run32_eq)

def box28422_14_gram43 : Tree 12 := .close 53 0xb197b1a5ba95a195ba75b97575a497b175915491b781951050a995b6b1a565a3a6535061b9a0ba90a690a94063a96197a097a6536072b0627632b061a940a34063a96197a0976097b16565a360727632a690a940a34063a9a6976197a097607276327190327097407340
private theorem box28422_14_gram43_checked : box28422_14_gram43.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram41_right = true :=
  Tree.checkToFrom_close_eq box28422_14_gram43_run (by decide +kernel)

def box28422_14_gram41 : Tree 12 := .split 30 0xa940a34063a9a697a097b0627632619063a9a697a940762060a9a697a0976072a940a0977692a091a940a097a174a190719092703270a94097407340 0 7 (175476098089294) box28422_14_gram42 box28422_14_gram43
private theorem box28422_14_gram41_checked : box28422_14_gram41.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram40_left = true :=
  Tree.checkToFrom_split_eq box28422_14_gram41_run box28422_14_gram41_left_eq box28422_14_gram41_right_eq box28422_14_gram42_checked box28422_14_gram43_checked

private def box28422_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram40_right.bind (run row28422Orientation.signs 32 0xb49660746072b9216490219076409276b165607465a36072b261a690649061902190764061979276b165607465a36072a690649061909270764061976074b463607297819871649071906190764063a9a6977184607484936072978198716490719076407184607460726490a6407640607264907620849364936072762063a960a9a697a9409830762060a9a69776926072a09197819871a940813064979276a174a0748074a190719092709740))).map Grid.toRows)
private def box28422_14_gram44_run0 : Option (Grid 12) := box28422_14_gram44_run0Rows.map Grid.ofRows
private theorem box28422_14_gram44_run0_eq : (box28422_14_gram40_right.bind (run row28422Orientation.signs 32 0xb49660746072b9216490219076409276b165607465a36072b261a690649061902190764061979276b165607465a36072a690649061909270764061976074b463607297819871649071906190764063a9a6977184607484936072978198716490719076407184607460726490a6407640607264907620849364936072762063a960a9a697a9409830762060a9a69776926072a09197819871a940813064979276a174a0748074a190719092709740)) = box28422_14_gram44_run0 := by decide +kernel

private def box28422_14_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram44_run0.bind (run row28422Orientation.signs 32 0xb49660746072b9216490219076409276b165607465a36072b261a690649061902190764061979276b165607465a36072a690649061909270764061976074b463607297819871649071906190764063a9a6977184607484936072978198716490719076407184607460726490a640))).map Grid.toRows)
private def box28422_14_gram44_run32 : Option (Grid 12) := box28422_14_gram44_run32Rows.map Grid.ofRows
private theorem box28422_14_gram44_run32_eq : (box28422_14_gram44_run0.bind (run row28422Orientation.signs 32 0xb49660746072b9216490219076409276b165607465a36072b261a690649061902190764061979276b165607465a36072a690649061909270764061976074b463607297819871649071906190764063a9a6977184607484936072978198716490719076407184607460726490a640)) = box28422_14_gram44_run32 := by decide +kernel

private def box28422_14_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram44_run32.bind (run row28422Orientation.signs 23 0xb49660746072b9216490219076409276b165607465a36072b261a690649061902190764061979276b165607465a3))).map Grid.toRows)
private def box28422_14_gram44_run64 : Option (Grid 12) := box28422_14_gram44_run64Rows.map Grid.ofRows
private theorem box28422_14_gram44_run64_eq : (box28422_14_gram44_run32.bind (run row28422Orientation.signs 23 0xb49660746072b9216490219076409276b165607465a36072b261a690649061902190764061979276b165607465a3)) = box28422_14_gram44_run64 := by decide +kernel

private theorem box28422_14_gram44_run : box28422_14_gram40_right.bind (run row28422Orientation.signs 87 0xb49660746072b9216490219076409276b165607465a36072b261a690649061902190764061979276b165607465a36072a690649061909270764061976074b463607297819871649071906190764063a9a6977184607484936072978198716490719076407184607460726490a6407640607264907620849364936072762063a960a9a697a9409830762060a9a69776926072a09197819871a940813064979276a174a0748074a190719092709740) = box28422_14_gram44_run64 :=
  run_from_eq row28422Orientation.signs 32 55 0xb49660746072b9216490219076409276b165607465a36072b261a690649061902190764061979276b165607465a36072a690649061909270764061976074b463607297819871649071906190764063a9a6977184607484936072978198716490719076407184607460726490a6407640607264907620849364936072762063a960a9a697a9409830762060a9a69776926072a09197819871a940813064979276a174a0748074a190719092709740 box28422_14_gram44_run0_eq (run_from_eq row28422Orientation.signs 32 23 0xb49660746072b9216490219076409276b165607465a36072b261a690649061902190764061979276b165607465a36072a690649061909270764061976074b463607297819871649071906190764063a9a6977184607484936072978198716490719076407184607460726490a640 box28422_14_gram44_run32_eq (box28422_14_gram44_run64_eq))

private def box28422_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram44_run64 0 0 4 7 (-85200568347397) false).map Grid.toRows)
private def box28422_14_gram44_left : Option (Grid 12) := box28422_14_gram44_leftRows.map Grid.ofRows
private theorem box28422_14_gram44_left_eq : splitChild? row28422Orientation.signs box28422_14_gram44_run64 0 0 4 7 (-85200568347397) false = box28422_14_gram44_left := by decide +kernel

private def box28422_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram44_run64 0 0 4 7 (-85200568347397) true).map Grid.toRows)
private def box28422_14_gram44_right : Option (Grid 12) := box28422_14_gram44_rightRows.map Grid.ofRows
private theorem box28422_14_gram44_right_eq : splitChild? row28422Orientation.signs box28422_14_gram44_run64 0 0 4 7 (-85200568347397) true = box28422_14_gram44_right := by decide +kernel

private def box28422_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram44_left.bind (run row28422Orientation.signs 32 0xb095b97575a450a4b084759154915091b781b481b061b4519510541050a995b6b496b1a565a3ba635041b921a690219063a9b398b2969276b1a554a350a3607254a19871b9a0ba90a9407640a340a6977184b084a07484936072b062987164907190927097407640))).map Grid.toRows)
private def box28422_14_gram45_run0 : Option (Grid 12) := box28422_14_gram45_run0Rows.map Grid.ofRows
private theorem box28422_14_gram45_run0_eq : (box28422_14_gram44_left.bind (run row28422Orientation.signs 32 0xb095b97575a450a4b084759154915091b781b481b061b4519510541050a995b6b496b1a565a3ba635041b921a690219063a9b398b2969276b1a554a350a3607254a19871b9a0ba90a9407640a340a6977184b084a07484936072b062987164907190927097407640)) = box28422_14_gram45_run0 := by decide +kernel

private def box28422_14_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram45_run0.bind (run row28422Orientation.signs 20 0xb095b97575a450a4b084759154915091b781b481b061b4519510541050a995b6b496b1a565a3ba63))).map Grid.toRows)
private def box28422_14_gram45_run32 : Option (Grid 12) := box28422_14_gram45_run32Rows.map Grid.ofRows
private theorem box28422_14_gram45_run32_eq : (box28422_14_gram45_run0.bind (run row28422Orientation.signs 20 0xb095b97575a450a4b084759154915091b781b481b061b4519510541050a995b6b496b1a565a3ba63)) = box28422_14_gram45_run32 := by decide +kernel

private theorem box28422_14_gram45_run : box28422_14_gram44_left.bind (run row28422Orientation.signs 52 0xb095b97575a450a4b084759154915091b781b481b061b4519510541050a995b6b496b1a565a3ba635041b921a690219063a9b398b2969276b1a554a350a3607254a19871b9a0ba90a9407640a340a6977184b084a07484936072b062987164907190927097407640) = box28422_14_gram45_run32 :=
  run_from_eq row28422Orientation.signs 32 20 0xb095b97575a450a4b084759154915091b781b481b061b4519510541050a995b6b496b1a565a3ba635041b921a690219063a9b398b2969276b1a554a350a3607254a19871b9a0ba90a9407640a340a6977184b084a07484936072b062987164907190927097407640 box28422_14_gram45_run0_eq (box28422_14_gram45_run32_eq)

def box28422_14_gram45 : Tree 12 := .close 52 0xb095b97575a450a4b084759154915091b781b481b061b4519510541050a995b6b496b1a565a3ba635041b921a690219063a9b398b2969276b1a554a350a3607254a19871b9a0ba90a9407640a340a6977184b084a07484936072b062987164907190927097407640
private theorem box28422_14_gram45_checked : box28422_14_gram45.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram44_left = true :=
  Tree.checkToFrom_close_eq box28422_14_gram45_run (by decide +kernel)

private def box28422_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram44_right.bind (run row28422Orientation.signs 31 0x61b8b1986197b986b1a5a174ba63978198718671a690869076906190a94086408130981063a9b398a69761977184a0748074607484936072987197407640))).map Grid.toRows)
private def box28422_14_gram46_run0 : Option (Grid 12) := box28422_14_gram46_run0Rows.map Grid.ofRows
private theorem box28422_14_gram46_run0_eq : (box28422_14_gram44_right.bind (run row28422Orientation.signs 31 0x61b8b1986197b986b1a5a174ba63978198718671a690869076906190a94086408130981063a9b398a69761977184a0748074607484936072987197407640)) = box28422_14_gram46_run0 := by decide +kernel

private theorem box28422_14_gram46_run : box28422_14_gram44_right.bind (run row28422Orientation.signs 31 0x61b8b1986197b986b1a5a174ba63978198718671a690869076906190a94086408130981063a9b398a69761977184a0748074607484936072987197407640) = box28422_14_gram46_run0 :=
  box28422_14_gram46_run0_eq

def box28422_14_gram46 : Tree 12 := .close 31 0x61b8b1986197b986b1a5a174ba63978198718671a690869076906190a94086408130981063a9b398a69761977184a0748074607484936072987197407640
private theorem box28422_14_gram46_checked : box28422_14_gram46.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram44_right = true :=
  Tree.checkToFrom_close_eq box28422_14_gram46_run (by decide +kernel)

def box28422_14_gram44 : Tree 12 := .split 87 0xb49660746072b9216490219076409276b165607465a36072b261a690649061902190764061979276b165607465a36072a690649061909270764061976074b463607297819871649071906190764063a9a6977184607484936072978198716490719076407184607460726490a6407640607264907620849364936072762063a960a9a697a9409830762060a9a69776926072a09197819871a940813064979276a174a0748074a190719092709740 4 7 (-85200568347397) box28422_14_gram45 box28422_14_gram46
private theorem box28422_14_gram44_checked : box28422_14_gram44.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram40_right = true :=
  Tree.checkToFrom_split_eq box28422_14_gram44_run box28422_14_gram44_left_eq box28422_14_gram44_right_eq box28422_14_gram45_checked box28422_14_gram46_checked

def box28422_14_gram40 : Tree 12 := .split 8 0xa097a940a097a940a097a094a9749740 4 7 (-96485009565134) box28422_14_gram41 box28422_14_gram44
private theorem box28422_14_gram40_checked : box28422_14_gram40.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram39_left = true :=
  Tree.checkToFrom_split_eq box28422_14_gram40_run box28422_14_gram40_left_eq box28422_14_gram40_right_eq box28422_14_gram41_checked box28422_14_gram44_checked

private def box28422_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram39_right.bind (run row28422Orientation.signs 1 0x7320))).map Grid.toRows)
private def box28422_14_gram47_run0 : Option (Grid 12) := box28422_14_gram47_run0Rows.map Grid.ofRows
private theorem box28422_14_gram47_run0_eq : (box28422_14_gram39_right.bind (run row28422Orientation.signs 1 0x7320)) = box28422_14_gram47_run0 := by decide +kernel

private theorem box28422_14_gram47_run : box28422_14_gram39_right.bind (run row28422Orientation.signs 1 0x7320) = box28422_14_gram47_run0 :=
  box28422_14_gram47_run0_eq

private def box28422_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram47_run0 0 0 4 7 (-96485009565134) false).map Grid.toRows)
private def box28422_14_gram47_left : Option (Grid 12) := box28422_14_gram47_leftRows.map Grid.ofRows
private theorem box28422_14_gram47_left_eq : splitChild? row28422Orientation.signs box28422_14_gram47_run0 0 0 4 7 (-96485009565134) false = box28422_14_gram47_left := by decide +kernel

private def box28422_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram47_run0 0 0 4 7 (-96485009565134) true).map Grid.toRows)
private def box28422_14_gram47_right : Option (Grid 12) := box28422_14_gram47_rightRows.map Grid.ofRows
private theorem box28422_14_gram47_right_eq : splitChild? row28422Orientation.signs box28422_14_gram47_run0 0 0 4 7 (-96485009565134) true = box28422_14_gram47_right := by decide +kernel

private def box28422_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram47_left.bind (run row28422Orientation.signs 4 0x4231213032707340))).map Grid.toRows)
private def box28422_14_gram48_run0 : Option (Grid 12) := box28422_14_gram48_run0Rows.map Grid.ofRows
private theorem box28422_14_gram48_run0_eq : (box28422_14_gram47_left.bind (run row28422Orientation.signs 4 0x4231213032707340)) = box28422_14_gram48_run0 := by decide +kernel

private theorem box28422_14_gram48_run : box28422_14_gram47_left.bind (run row28422Orientation.signs 4 0x4231213032707340) = box28422_14_gram48_run0 :=
  box28422_14_gram48_run0_eq

private def box28422_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram48_run0 0 0 0 7 (198044980524768) false).map Grid.toRows)
private def box28422_14_gram48_left : Option (Grid 12) := box28422_14_gram48_leftRows.map Grid.ofRows
private theorem box28422_14_gram48_left_eq : splitChild? row28422Orientation.signs box28422_14_gram48_run0 0 0 0 7 (198044980524768) false = box28422_14_gram48_left := by decide +kernel

private def box28422_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram48_run0 0 0 0 7 (198044980524768) true).map Grid.toRows)
private def box28422_14_gram48_right : Option (Grid 12) := box28422_14_gram48_rightRows.map Grid.ofRows
private theorem box28422_14_gram48_right_eq : splitChild? row28422Orientation.signs box28422_14_gram48_run0 0 0 0 7 (198044980524768) true = box28422_14_gram48_right := by decide +kernel

private def box28422_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram48_left.bind (run row28422Orientation.signs 28 0x649760727632762163a9a697619760977621a9406197a0976193a94063a9a697a097a9402130a097a9742173769271909270327097407340))).map Grid.toRows)
private def box28422_14_gram49_run0 : Option (Grid 12) := box28422_14_gram49_run0Rows.map Grid.ofRows
private theorem box28422_14_gram49_run0_eq : (box28422_14_gram48_left.bind (run row28422Orientation.signs 28 0x649760727632762163a9a697619760977621a9406197a0976193a94063a9a697a097a9402130a097a9742173769271909270327097407340)) = box28422_14_gram49_run0 := by decide +kernel

private theorem box28422_14_gram49_run : box28422_14_gram48_left.bind (run row28422Orientation.signs 28 0x649760727632762163a9a697619760977621a9406197a0976193a94063a9a697a097a9402130a097a9742173769271909270327097407340) = box28422_14_gram49_run0 :=
  box28422_14_gram49_run0_eq

private def box28422_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram49_run0 0 0 4 7 (-107769450782871) false).map Grid.toRows)
private def box28422_14_gram49_left : Option (Grid 12) := box28422_14_gram49_leftRows.map Grid.ofRows
private theorem box28422_14_gram49_left_eq : splitChild? row28422Orientation.signs box28422_14_gram49_run0 0 0 4 7 (-107769450782871) false = box28422_14_gram49_left := by decide +kernel

private def box28422_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram49_run0 0 0 4 7 (-107769450782871) true).map Grid.toRows)
private def box28422_14_gram49_right : Option (Grid 12) := box28422_14_gram49_rightRows.map Grid.ofRows
private theorem box28422_14_gram49_right_eq : splitChild? row28422Orientation.signs box28422_14_gram49_run0 0 0 4 7 (-107769450782871) true = box28422_14_gram49_right := by decide +kernel

private def box28422_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram49_left.bind (run row28422Orientation.signs 32 0x21b821b7b796b2969276b1a57632b981b781b971ba51ba906397b796b1a5b061ba9061976072b0627632b061639761976097b1a5607276328271ba90a190a94021306397b084a07484938073b0627642b4329871b47164907190927042703270974073407140))).map Grid.toRows)
private def box28422_14_gram50_run0 : Option (Grid 12) := box28422_14_gram50_run0Rows.map Grid.ofRows
private theorem box28422_14_gram50_run0_eq : (box28422_14_gram49_left.bind (run row28422Orientation.signs 32 0x21b821b7b796b2969276b1a57632b981b781b971ba51ba906397b796b1a5b061ba9061976072b0627632b061639761976097b1a5607276328271ba90a190a94021306397b084a07484938073b0627642b4329871b47164907190927042703270974073407140)) = box28422_14_gram50_run0 := by decide +kernel

private def box28422_14_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram50_run0.bind (run row28422Orientation.signs 19 0x21b821b7b796b2969276b1a57632b981b781b971ba51ba906397b796b1a5b061ba9061976072))).map Grid.toRows)
private def box28422_14_gram50_run32 : Option (Grid 12) := box28422_14_gram50_run32Rows.map Grid.ofRows
private theorem box28422_14_gram50_run32_eq : (box28422_14_gram50_run0.bind (run row28422Orientation.signs 19 0x21b821b7b796b2969276b1a57632b981b781b971ba51ba906397b796b1a5b061ba9061976072)) = box28422_14_gram50_run32 := by decide +kernel

private theorem box28422_14_gram50_run : box28422_14_gram49_left.bind (run row28422Orientation.signs 51 0x21b821b7b796b2969276b1a57632b981b781b971ba51ba906397b796b1a5b061ba9061976072b0627632b061639761976097b1a5607276328271ba90a190a94021306397b084a07484938073b0627642b4329871b47164907190927042703270974073407140) = box28422_14_gram50_run32 :=
  run_from_eq row28422Orientation.signs 32 19 0x21b821b7b796b2969276b1a57632b981b781b971ba51ba906397b796b1a5b061ba9061976072b0627632b061639761976097b1a5607276328271ba90a190a94021306397b084a07484938073b0627642b4329871b47164907190927042703270974073407140 box28422_14_gram50_run0_eq (box28422_14_gram50_run32_eq)

def box28422_14_gram50 : Tree 12 := .close 51 0x21b821b7b796b2969276b1a57632b981b781b971ba51ba906397b796b1a5b061ba9061976072b0627632b061639761976097b1a5607276328271ba90a190a94021306397b084a07484938073b0627642b4329871b47164907190927042703270974073407140
private theorem box28422_14_gram50_checked : box28422_14_gram50.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram49_left = true :=
  Tree.checkToFrom_close_eq box28422_14_gram50_run (by decide +kernel)

private def box28422_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram49_right.bind (run row28422Orientation.signs 32 0xb781b72121b821b6b296b1a5b9a0ba90a190a940b0616197a097b16565a36072b06276328271a690a940a3402130a697639761976097a074607276426490719092704270327097407340))).map Grid.toRows)
private def box28422_14_gram51_run0 : Option (Grid 12) := box28422_14_gram51_run0Rows.map Grid.ofRows
private theorem box28422_14_gram51_run0_eq : (box28422_14_gram49_right.bind (run row28422Orientation.signs 32 0xb781b72121b821b6b296b1a5b9a0ba90a190a940b0616197a097b16565a36072b06276328271a690a940a3402130a697639761976097a074607276426490719092704270327097407340)) = box28422_14_gram51_run0 := by decide +kernel

private def box28422_14_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram51_run0.bind (run row28422Orientation.signs 5 0xb781b72121b821b6b296))).map Grid.toRows)
private def box28422_14_gram51_run32 : Option (Grid 12) := box28422_14_gram51_run32Rows.map Grid.ofRows
private theorem box28422_14_gram51_run32_eq : (box28422_14_gram51_run0.bind (run row28422Orientation.signs 5 0xb781b72121b821b6b296)) = box28422_14_gram51_run32 := by decide +kernel

private theorem box28422_14_gram51_run : box28422_14_gram49_right.bind (run row28422Orientation.signs 37 0xb781b72121b821b6b296b1a5b9a0ba90a190a940b0616197a097b16565a36072b06276328271a690a940a3402130a697639761976097a074607276426490719092704270327097407340) = box28422_14_gram51_run32 :=
  run_from_eq row28422Orientation.signs 32 5 0xb781b72121b821b6b296b1a5b9a0ba90a190a940b0616197a097b16565a36072b06276328271a690a940a3402130a697639761976097a074607276426490719092704270327097407340 box28422_14_gram51_run0_eq (box28422_14_gram51_run32_eq)

def box28422_14_gram51 : Tree 12 := .close 37 0xb781b72121b821b6b296b1a5b9a0ba90a190a940b0616197a097b16565a36072b06276328271a690a940a3402130a697639761976097a074607276426490719092704270327097407340
private theorem box28422_14_gram51_checked : box28422_14_gram51.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram49_right = true :=
  Tree.checkToFrom_close_eq box28422_14_gram51_run (by decide +kernel)

def box28422_14_gram49 : Tree 12 := .split 28 0x649760727632762163a9a697619760977621a9406197a0976193a94063a9a697a097a9402130a097a9742173769271909270327097407340 4 7 (-107769450782871) box28422_14_gram50 box28422_14_gram51
private theorem box28422_14_gram49_checked : box28422_14_gram49.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram48_left = true :=
  Tree.checkToFrom_split_eq box28422_14_gram49_run box28422_14_gram49_left_eq box28422_14_gram49_right_eq box28422_14_gram50_checked box28422_14_gram51_checked

private def box28422_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram48_right.bind (run row28422Orientation.signs 14 0x6497a09776926190928382712130a974719092703270974073407320))).map Grid.toRows)
private def box28422_14_gram52_run0 : Option (Grid 12) := box28422_14_gram52_run0Rows.map Grid.ofRows
private theorem box28422_14_gram52_run0_eq : (box28422_14_gram48_right.bind (run row28422Orientation.signs 14 0x6497a09776926190928382712130a974719092703270974073407320)) = box28422_14_gram52_run0 := by decide +kernel

private theorem box28422_14_gram52_run : box28422_14_gram48_right.bind (run row28422Orientation.signs 14 0x6497a09776926190928382712130a974719092703270974073407320) = box28422_14_gram52_run0 :=
  box28422_14_gram52_run0_eq

private def box28422_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram52_run0 0 0 4 7 (-107769450782871) false).map Grid.toRows)
private def box28422_14_gram52_left : Option (Grid 12) := box28422_14_gram52_leftRows.map Grid.ofRows
private theorem box28422_14_gram52_left_eq : splitChild? row28422Orientation.signs box28422_14_gram52_run0 0 0 4 7 (-107769450782871) false = box28422_14_gram52_left := by decide +kernel

private def box28422_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram52_run0 0 0 4 7 (-107769450782871) true).map Grid.toRows)
private def box28422_14_gram52_right : Option (Grid 12) := box28422_14_gram52_rightRows.map Grid.ofRows
private theorem box28422_14_gram52_right_eq : splitChild? row28422Orientation.signs box28422_14_gram52_run0 0 0 4 7 (-107769450782871) true = box28422_14_gram52_right := by decide +kernel

private def box28422_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram52_left.bind (run row28422Orientation.signs 16 0x6197b06276426490609760727642421064972173974376929270974073407140))).map Grid.toRows)
private def box28422_14_gram53_run0 : Option (Grid 12) := box28422_14_gram53_run0Rows.map Grid.ofRows
private theorem box28422_14_gram53_run0_eq : (box28422_14_gram52_left.bind (run row28422Orientation.signs 16 0x6197b06276426490609760727642421064972173974376929270974073407140)) = box28422_14_gram53_run0 := by decide +kernel

private theorem box28422_14_gram53_run : box28422_14_gram52_left.bind (run row28422Orientation.signs 16 0x6197b06276426490609760727642421064972173974376929270974073407140) = box28422_14_gram53_run0 :=
  box28422_14_gram53_run0_eq

private def box28422_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram53_run0 0 0 0 7 (203687201133637) false).map Grid.toRows)
private def box28422_14_gram53_left : Option (Grid 12) := box28422_14_gram53_leftRows.map Grid.ofRows
private theorem box28422_14_gram53_left_eq : splitChild? row28422Orientation.signs box28422_14_gram53_run0 0 0 0 7 (203687201133637) false = box28422_14_gram53_left := by decide +kernel

private def box28422_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram53_run0 0 0 0 7 (203687201133637) true).map Grid.toRows)
private def box28422_14_gram53_right : Option (Grid 12) := box28422_14_gram53_rightRows.map Grid.ofRows
private theorem box28422_14_gram53_right_eq : splitChild? row28422Orientation.signs box28422_14_gram53_run0 0 0 0 7 (203687201133637) true = box28422_14_gram53_right := by decide +kernel

private def box28422_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram53_left.bind (run row28422Orientation.signs 32 0x21b6b1a5b283b352b26152615321ba90b3986197b1a552a3a2732173b062763263715261ba90a1907190a9409840a3409730213061976097b084a274a074849398738273217380737632b432b471637142703270974073407140))).map Grid.toRows)
private def box28422_14_gram54_run0 : Option (Grid 12) := box28422_14_gram54_run0Rows.map Grid.ofRows
private theorem box28422_14_gram54_run0_eq : (box28422_14_gram53_left.bind (run row28422Orientation.signs 32 0x21b6b1a5b283b352b26152615321ba90b3986197b1a552a3a2732173b062763263715261ba90a1907190a9409840a3409730213061976097b084a274a074849398738273217380737632b432b471637142703270974073407140)) = box28422_14_gram54_run0 := by decide +kernel

private def box28422_14_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram54_run0.bind (run row28422Orientation.signs 13 0x21b6b1a5b283b352b26152615321ba90b3986197b1a552a3a273))).map Grid.toRows)
private def box28422_14_gram54_run32 : Option (Grid 12) := box28422_14_gram54_run32Rows.map Grid.ofRows
private theorem box28422_14_gram54_run32_eq : (box28422_14_gram54_run0.bind (run row28422Orientation.signs 13 0x21b6b1a5b283b352b26152615321ba90b3986197b1a552a3a273)) = box28422_14_gram54_run32 := by decide +kernel

private theorem box28422_14_gram54_run : box28422_14_gram53_left.bind (run row28422Orientation.signs 45 0x21b6b1a5b283b352b26152615321ba90b3986197b1a552a3a2732173b062763263715261ba90a1907190a9409840a3409730213061976097b084a274a074849398738273217380737632b432b471637142703270974073407140) = box28422_14_gram54_run32 :=
  run_from_eq row28422Orientation.signs 32 13 0x21b6b1a5b283b352b26152615321ba90b3986197b1a552a3a2732173b062763263715261ba90a1907190a9409840a3409730213061976097b084a274a074849398738273217380737632b432b471637142703270974073407140 box28422_14_gram54_run0_eq (box28422_14_gram54_run32_eq)

def box28422_14_gram54 : Tree 12 := .close 45 0x21b6b1a5b283b352b26152615321ba90b3986197b1a552a3a2732173b062763263715261ba90a1907190a9409840a3409730213061976097b084a274a074849398738273217380737632b432b471637142703270974073407140
private theorem box28422_14_gram54_checked : box28422_14_gram54.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram53_left = true :=
  Tree.checkToFrom_close_eq box28422_14_gram54_run (by decide +kernel)

private def box28422_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram53_right.bind (run row28422Orientation.signs 3 0x407373407320))).map Grid.toRows)
private def box28422_14_gram55_run0 : Option (Grid 12) := box28422_14_gram55_run0Rows.map Grid.ofRows
private theorem box28422_14_gram55_run0_eq : (box28422_14_gram53_right.bind (run row28422Orientation.signs 3 0x407373407320)) = box28422_14_gram55_run0 := by decide +kernel

private theorem box28422_14_gram55_run : box28422_14_gram53_right.bind (run row28422Orientation.signs 3 0x407373407320) = box28422_14_gram55_run0 :=
  box28422_14_gram55_run0_eq

def box28422_14_gram55 : Tree 12 := .close 3 0x407373407320
private theorem box28422_14_gram55_checked : box28422_14_gram55.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram53_right = true :=
  Tree.checkToFrom_close_eq box28422_14_gram55_run (by decide +kernel)

def box28422_14_gram53 : Tree 12 := .split 16 0x6197b06276426490609760727642421064972173974376929270974073407140 0 7 (203687201133637) box28422_14_gram54 box28422_14_gram55
private theorem box28422_14_gram53_checked : box28422_14_gram53.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram52_left = true :=
  Tree.checkToFrom_split_eq box28422_14_gram53_run box28422_14_gram53_left_eq box28422_14_gram53_right_eq box28422_14_gram54_checked box28422_14_gram55_checked

private def box28422_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram52_right.bind (run row28422Orientation.signs 32 0x32b7b387b796b296b981b781b971b796b1a5b9a0ba90b062b061b9a061976097b1a560727642b061ba906490619760976072b0627642b061649061976097b1a5607276426490a190a94064976097a07476926072764298719270427097407140))).map Grid.toRows)
private def box28422_14_gram56_run0 : Option (Grid 12) := box28422_14_gram56_run0Rows.map Grid.ofRows
private theorem box28422_14_gram56_run0_eq : (box28422_14_gram52_right.bind (run row28422Orientation.signs 32 0x32b7b387b796b296b981b781b971b796b1a5b9a0ba90b062b061b9a061976097b1a560727642b061ba906490619760976072b0627642b061649061976097b1a5607276426490a190a94064976097a07476926072764298719270427097407140)) = box28422_14_gram56_run0 := by decide +kernel

private def box28422_14_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram56_run0.bind (run row28422Orientation.signs 16 0x32b7b387b796b296b981b781b971b796b1a5b9a0ba90b062b061b9a061976097))).map Grid.toRows)
private def box28422_14_gram56_run32 : Option (Grid 12) := box28422_14_gram56_run32Rows.map Grid.ofRows
private theorem box28422_14_gram56_run32_eq : (box28422_14_gram56_run0.bind (run row28422Orientation.signs 16 0x32b7b387b796b296b981b781b971b796b1a5b9a0ba90b062b061b9a061976097)) = box28422_14_gram56_run32 := by decide +kernel

private theorem box28422_14_gram56_run : box28422_14_gram52_right.bind (run row28422Orientation.signs 48 0x32b7b387b796b296b981b781b971b796b1a5b9a0ba90b062b061b9a061976097b1a560727642b061ba906490619760976072b0627642b061649061976097b1a5607276426490a190a94064976097a07476926072764298719270427097407140) = box28422_14_gram56_run32 :=
  run_from_eq row28422Orientation.signs 32 16 0x32b7b387b796b296b981b781b971b796b1a5b9a0ba90b062b061b9a061976097b1a560727642b061ba906490619760976072b0627642b061649061976097b1a5607276426490a190a94064976097a07476926072764298719270427097407140 box28422_14_gram56_run0_eq (box28422_14_gram56_run32_eq)

def box28422_14_gram56 : Tree 12 := .close 48 0x32b7b387b796b296b981b781b971b796b1a5b9a0ba90b062b061b9a061976097b1a560727642b061ba906490619760976072b0627642b061649061976097b1a5607276426490a190a94064976097a07476926072764298719270427097407140
private theorem box28422_14_gram56_checked : box28422_14_gram56.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram52_right = true :=
  Tree.checkToFrom_close_eq box28422_14_gram56_run (by decide +kernel)

def box28422_14_gram52 : Tree 12 := .split 14 0x6497a09776926190928382712130a974719092703270974073407320 4 7 (-107769450782871) box28422_14_gram53 box28422_14_gram56
private theorem box28422_14_gram52_checked : box28422_14_gram52.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram48_right = true :=
  Tree.checkToFrom_split_eq box28422_14_gram52_run box28422_14_gram52_left_eq box28422_14_gram52_right_eq box28422_14_gram53_checked box28422_14_gram56_checked

def box28422_14_gram48 : Tree 12 := .split 4 0x4231213032707340 0 7 (198044980524768) box28422_14_gram49 box28422_14_gram52
private theorem box28422_14_gram48_checked : box28422_14_gram48.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram47_left = true :=
  Tree.checkToFrom_split_eq box28422_14_gram48_run box28422_14_gram48_left_eq box28422_14_gram48_right_eq box28422_14_gram49_checked box28422_14_gram52_checked

private def box28422_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram47_right.bind (run row28422Orientation.signs 15 0x6493619363a9a6977692a940a07442312130a097a9749270327097407340))).map Grid.toRows)
private def box28422_14_gram57_run0 : Option (Grid 12) := box28422_14_gram57_run0Rows.map Grid.ofRows
private theorem box28422_14_gram57_run0_eq : (box28422_14_gram47_right.bind (run row28422Orientation.signs 15 0x6493619363a9a6977692a940a07442312130a097a9749270327097407340)) = box28422_14_gram57_run0 := by decide +kernel

private theorem box28422_14_gram57_run : box28422_14_gram47_right.bind (run row28422Orientation.signs 15 0x6493619363a9a6977692a940a07442312130a097a9749270327097407340) = box28422_14_gram57_run0 :=
  box28422_14_gram57_run0_eq

private def box28422_14_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram57_run0 0 0 0 7 (198044980524768) false).map Grid.toRows)
private def box28422_14_gram57_left : Option (Grid 12) := box28422_14_gram57_leftRows.map Grid.ofRows
private theorem box28422_14_gram57_left_eq : splitChild? row28422Orientation.signs box28422_14_gram57_run0 0 0 0 7 (198044980524768) false = box28422_14_gram57_left := by decide +kernel

private def box28422_14_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram57_run0 0 0 0 7 (198044980524768) true).map Grid.toRows)
private def box28422_14_gram57_right : Option (Grid 12) := box28422_14_gram57_rightRows.map Grid.ofRows
private theorem box28422_14_gram57_right_eq : splitChild? row28422Orientation.signs box28422_14_gram57_run0 0 0 0 7 (198044980524768) true = box28422_14_gram57_right := by decide +kernel

private def box28422_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram57_left.bind (run row28422Orientation.signs 32 0xba63ba53b382b35263718271b2615261ba515321a690a19071902190976092602160a9406197a0976097b387b18752b6b7969276b16565a38193607298716371b7615261a69076907190219092709760a9406197a09760979276b16565a3819360729871a6907690719061909760a94063a96197a0976097819360727632a94063a9a697a0977632a94063a9a697a0747642987171904270327097407340))).map Grid.toRows)
private def box28422_14_gram58_run0 : Option (Grid 12) := box28422_14_gram58_run0Rows.map Grid.ofRows
private theorem box28422_14_gram58_run0_eq : (box28422_14_gram57_left.bind (run row28422Orientation.signs 32 0xba63ba53b382b35263718271b2615261ba515321a690a19071902190976092602160a9406197a0976097b387b18752b6b7969276b16565a38193607298716371b7615261a69076907190219092709760a9406197a09760979276b16565a3819360729871a6907690719061909760a94063a96197a0976097819360727632a94063a9a697a0977632a94063a9a697a0747642987171904270327097407340)) = box28422_14_gram58_run0 := by decide +kernel

private def box28422_14_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram58_run0.bind (run row28422Orientation.signs 32 0xba63ba53b382b35263718271b2615261ba515321a690a19071902190976092602160a9406197a0976097b387b18752b6b7969276b16565a38193607298716371b7615261a69076907190219092709760a9406197a09760979276b16565a3))).map Grid.toRows)
private def box28422_14_gram58_run32 : Option (Grid 12) := box28422_14_gram58_run32Rows.map Grid.ofRows
private theorem box28422_14_gram58_run32_eq : (box28422_14_gram58_run0.bind (run row28422Orientation.signs 32 0xba63ba53b382b35263718271b2615261ba515321a690a19071902190976092602160a9406197a0976097b387b18752b6b7969276b16565a38193607298716371b7615261a69076907190219092709760a9406197a09760979276b16565a3)) = box28422_14_gram58_run32 := by decide +kernel

private def box28422_14_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram58_run32.bind (run row28422Orientation.signs 15 0xba63ba53b382b35263718271b2615261ba515321a690a190719021909760))).map Grid.toRows)
private def box28422_14_gram58_run64 : Option (Grid 12) := box28422_14_gram58_run64Rows.map Grid.ofRows
private theorem box28422_14_gram58_run64_eq : (box28422_14_gram58_run32.bind (run row28422Orientation.signs 15 0xba63ba53b382b35263718271b2615261ba515321a690a190719021909760)) = box28422_14_gram58_run64 := by decide +kernel

private theorem box28422_14_gram58_run : box28422_14_gram57_left.bind (run row28422Orientation.signs 79 0xba63ba53b382b35263718271b2615261ba515321a690a19071902190976092602160a9406197a0976097b387b18752b6b7969276b16565a38193607298716371b7615261a69076907190219092709760a9406197a09760979276b16565a3819360729871a6907690719061909760a94063a96197a0976097819360727632a94063a9a697a0977632a94063a9a697a0747642987171904270327097407340) = box28422_14_gram58_run64 :=
  run_from_eq row28422Orientation.signs 32 47 0xba63ba53b382b35263718271b2615261ba515321a690a19071902190976092602160a9406197a0976097b387b18752b6b7969276b16565a38193607298716371b7615261a69076907190219092709760a9406197a09760979276b16565a3819360729871a6907690719061909760a94063a96197a0976097819360727632a94063a9a697a0977632a94063a9a697a0747642987171904270327097407340 box28422_14_gram58_run0_eq (run_from_eq row28422Orientation.signs 32 15 0xba63ba53b382b35263718271b2615261ba515321a690a19071902190976092602160a9406197a0976097b387b18752b6b7969276b16565a38193607298716371b7615261a69076907190219092709760a9406197a09760979276b16565a3 box28422_14_gram58_run32_eq (box28422_14_gram58_run64_eq))

def box28422_14_gram58 : Tree 12 := .close 79 0xba63ba53b382b35263718271b2615261ba515321a690a19071902190976092602160a9406197a0976097b387b18752b6b7969276b16565a38193607298716371b7615261a69076907190219092709760a9406197a09760979276b16565a3819360729871a6907690719061909760a94063a96197a0976097819360727632a94063a9a697a0977632a94063a9a697a0747642987171904270327097407340
private theorem box28422_14_gram58_checked : box28422_14_gram58.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram57_left = true :=
  Tree.checkToFrom_close_eq box28422_14_gram58_run (by decide +kernel)

private def box28422_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram57_right.bind (run row28422Orientation.signs 14 0x64906072763263a9a6977642a9406497a07476424270327097407340))).map Grid.toRows)
private def box28422_14_gram59_run0 : Option (Grid 12) := box28422_14_gram59_run0Rows.map Grid.ofRows
private theorem box28422_14_gram59_run0_eq : (box28422_14_gram57_right.bind (run row28422Orientation.signs 14 0x64906072763263a9a6977642a9406497a07476424270327097407340)) = box28422_14_gram59_run0 := by decide +kernel

private theorem box28422_14_gram59_run : box28422_14_gram57_right.bind (run row28422Orientation.signs 14 0x64906072763263a9a6977642a9406497a07476424270327097407340) = box28422_14_gram59_run0 :=
  box28422_14_gram59_run0_eq

private def box28422_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram59_run0 0 0 4 7 (-85200568347397) false).map Grid.toRows)
private def box28422_14_gram59_left : Option (Grid 12) := box28422_14_gram59_leftRows.map Grid.ofRows
private theorem box28422_14_gram59_left_eq : splitChild? row28422Orientation.signs box28422_14_gram59_run0 0 0 4 7 (-85200568347397) false = box28422_14_gram59_left := by decide +kernel

private def box28422_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_14_gram59_run0 0 0 4 7 (-85200568347397) true).map Grid.toRows)
private def box28422_14_gram59_right : Option (Grid 12) := box28422_14_gram59_rightRows.map Grid.ofRows
private theorem box28422_14_gram59_right_eq : splitChild? row28422Orientation.signs box28422_14_gram59_run0 0 0 4 7 (-85200568347397) true = box28422_14_gram59_right := by decide +kernel

private def box28422_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram59_left.bind (run row28422Orientation.signs 27 0x706276b1b781b1a5ba90b06161976097b16565a36072b062a6907690a190a940a340639761976097a074607276427190427097407340))).map Grid.toRows)
private def box28422_14_gram60_run0 : Option (Grid 12) := box28422_14_gram60_run0Rows.map Grid.ofRows
private theorem box28422_14_gram60_run0_eq : (box28422_14_gram59_left.bind (run row28422Orientation.signs 27 0x706276b1b781b1a5ba90b06161976097b16565a36072b062a6907690a190a940a340639761976097a074607276427190427097407340)) = box28422_14_gram60_run0 := by decide +kernel

private theorem box28422_14_gram60_run : box28422_14_gram59_left.bind (run row28422Orientation.signs 27 0x706276b1b781b1a5ba90b06161976097b16565a36072b062a6907690a190a940a340639761976097a074607276427190427097407340) = box28422_14_gram60_run0 :=
  box28422_14_gram60_run0_eq

def box28422_14_gram60 : Tree 12 := .close 27 0x706276b1b781b1a5ba90b06161976097b16565a36072b062a6907690a190a940a340639761976097a074607276427190427097407340
private theorem box28422_14_gram60_checked : box28422_14_gram60.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram59_left = true :=
  Tree.checkToFrom_close_eq box28422_14_gram60_run (by decide +kernel)

private def box28422_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_14_gram59_right.bind (run row28422Orientation.signs 16 0x6290926092766092607292717690719021909270972060979276607297407640))).map Grid.toRows)
private def box28422_14_gram61_run0 : Option (Grid 12) := box28422_14_gram61_run0Rows.map Grid.ofRows
private theorem box28422_14_gram61_run0_eq : (box28422_14_gram59_right.bind (run row28422Orientation.signs 16 0x6290926092766092607292717690719021909270972060979276607297407640)) = box28422_14_gram61_run0 := by decide +kernel

private theorem box28422_14_gram61_run : box28422_14_gram59_right.bind (run row28422Orientation.signs 16 0x6290926092766092607292717690719021909270972060979276607297407640) = box28422_14_gram61_run0 :=
  box28422_14_gram61_run0_eq

def box28422_14_gram61 : Tree 12 := .close 16 0x6290926092766092607292717690719021909270972060979276607297407640
private theorem box28422_14_gram61_checked : box28422_14_gram61.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram59_right = true :=
  Tree.checkToFrom_close_eq box28422_14_gram61_run (by decide +kernel)

def box28422_14_gram59 : Tree 12 := .split 14 0x64906072763263a9a6977642a9406497a07476424270327097407340 4 7 (-85200568347397) box28422_14_gram60 box28422_14_gram61
private theorem box28422_14_gram59_checked : box28422_14_gram59.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram57_right = true :=
  Tree.checkToFrom_split_eq box28422_14_gram59_run box28422_14_gram59_left_eq box28422_14_gram59_right_eq box28422_14_gram60_checked box28422_14_gram61_checked

def box28422_14_gram57 : Tree 12 := .split 15 0x6493619363a9a6977692a940a07442312130a097a9749270327097407340 0 7 (198044980524768) box28422_14_gram58 box28422_14_gram59
private theorem box28422_14_gram57_checked : box28422_14_gram57.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram47_right = true :=
  Tree.checkToFrom_split_eq box28422_14_gram57_run box28422_14_gram57_left_eq box28422_14_gram57_right_eq box28422_14_gram58_checked box28422_14_gram59_checked

def box28422_14_gram47 : Tree 12 := .split 1 0x7320 4 7 (-96485009565134) box28422_14_gram48 box28422_14_gram57
private theorem box28422_14_gram47_checked : box28422_14_gram47.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram39_right = true :=
  Tree.checkToFrom_split_eq box28422_14_gram47_run box28422_14_gram47_left_eq box28422_14_gram47_right_eq box28422_14_gram48_checked box28422_14_gram57_checked

def box28422_14_gram39 : Tree 12 := .split 1 0x42a7 0 7 (186760539307031) box28422_14_gram40 box28422_14_gram47
theorem box28422_14_gram39_checked : box28422_14_gram39.checkToFrom row28422Orientation.signs (fun _ => false) box28422_14_gram38_left = true :=
  Tree.checkToFrom_split_eq box28422_14_gram39_run box28422_14_gram39_left_eq box28422_14_gram39_right_eq box28422_14_gram40_checked box28422_14_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
