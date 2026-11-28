module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box13.Bounds

/-! # Gram checks for row 27689 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram36_left.bind (run row27689Orientation.signs 2 0x43b9b387))).map Grid.toRows)
private def box27689_13_gram37_run0 : Option (Grid 12) := box27689_13_gram37_run0Rows.map Grid.ofRows
private theorem box27689_13_gram37_run0_eq : (box27689_13_gram36_left.bind (run row27689Orientation.signs 2 0x43b9b387)) = box27689_13_gram37_run0 := by decide +kernel

private theorem box27689_13_gram37_run : box27689_13_gram36_left.bind (run row27689Orientation.signs 2 0x43b9b387) = box27689_13_gram37_run0 :=
  box27689_13_gram37_run0_eq

private def box27689_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram37_run0 0 0 1 7 (-49564264991084) false).map Grid.toRows)
private def box27689_13_gram37_left : Option (Grid 12) := box27689_13_gram37_leftRows.map Grid.ofRows
private theorem box27689_13_gram37_left_eq : splitChild? row27689Orientation.signs box27689_13_gram37_run0 0 0 1 7 (-49564264991084) false = box27689_13_gram37_left := by decide +kernel

private def box27689_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram37_run0 0 0 1 7 (-49564264991084) true).map Grid.toRows)
private def box27689_13_gram37_right : Option (Grid 12) := box27689_13_gram37_rightRows.map Grid.ofRows
private theorem box27689_13_gram37_right_eq : splitChild? row27689Orientation.signs box27689_13_gram37_run0 0 0 1 7 (-49564264991084) true = box27689_13_gram37_right := by decide +kernel

private def box27689_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram37_left.bind (run row27689Orientation.signs 6 0x4031437143a7a087a4717031))).map Grid.toRows)
private def box27689_13_gram38_run0 : Option (Grid 12) := box27689_13_gram38_run0Rows.map Grid.ofRows
private theorem box27689_13_gram38_run0_eq : (box27689_13_gram37_left.bind (run row27689Orientation.signs 6 0x4031437143a7a087a4717031)) = box27689_13_gram38_run0 := by decide +kernel

private theorem box27689_13_gram38_run : box27689_13_gram37_left.bind (run row27689Orientation.signs 6 0x4031437143a7a087a4717031) = box27689_13_gram38_run0 :=
  box27689_13_gram38_run0_eq

private def box27689_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram38_run0 0 0 3 7 (42763526122912) false).map Grid.toRows)
private def box27689_13_gram38_left : Option (Grid 12) := box27689_13_gram38_leftRows.map Grid.ofRows
private theorem box27689_13_gram38_left_eq : splitChild? row27689Orientation.signs box27689_13_gram38_run0 0 0 3 7 (42763526122912) false = box27689_13_gram38_left := by decide +kernel

private def box27689_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram38_run0 0 0 3 7 (42763526122912) true).map Grid.toRows)
private def box27689_13_gram38_right : Option (Grid 12) := box27689_13_gram38_rightRows.map Grid.ofRows
private theorem box27689_13_gram38_right_eq : splitChild? row27689Orientation.signs box27689_13_gram38_run0 0 0 3 7 (42763526122912) true = box27689_13_gram38_right := by decide +kernel

private def box27689_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram38_left.bind (run row27689Orientation.signs 8 0x317443b9b490b387b783b08380734371))).map Grid.toRows)
private def box27689_13_gram39_run0 : Option (Grid 12) := box27689_13_gram39_run0Rows.map Grid.ofRows
private theorem box27689_13_gram39_run0_eq : (box27689_13_gram38_left.bind (run row27689Orientation.signs 8 0x317443b9b490b387b783b08380734371)) = box27689_13_gram39_run0 := by decide +kernel

private theorem box27689_13_gram39_run : box27689_13_gram38_left.bind (run row27689Orientation.signs 8 0x317443b9b490b387b783b08380734371) = box27689_13_gram39_run0 :=
  box27689_13_gram39_run0_eq

def box27689_13_gram39 : Tree 12 := .close 8 0x317443b9b490b387b783b08380734371
private theorem box27689_13_gram39_checked : box27689_13_gram39.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram38_left = true :=
  Tree.checkToFrom_close_eq box27689_13_gram39_run (by decide +kernel)

private def box27689_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram38_right.bind (run row27689Orientation.signs 1 0xa387))).map Grid.toRows)
private def box27689_13_gram40_run0 : Option (Grid 12) := box27689_13_gram40_run0Rows.map Grid.ofRows
private theorem box27689_13_gram40_run0_eq : (box27689_13_gram38_right.bind (run row27689Orientation.signs 1 0xa387)) = box27689_13_gram40_run0 := by decide +kernel

private theorem box27689_13_gram40_run : box27689_13_gram38_right.bind (run row27689Orientation.signs 1 0xa387) = box27689_13_gram40_run0 :=
  box27689_13_gram40_run0_eq

private def box27689_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram40_run0 0 0 1 7 (-60505251435462) false).map Grid.toRows)
private def box27689_13_gram40_left : Option (Grid 12) := box27689_13_gram40_leftRows.map Grid.ofRows
private theorem box27689_13_gram40_left_eq : splitChild? row27689Orientation.signs box27689_13_gram40_run0 0 0 1 7 (-60505251435462) false = box27689_13_gram40_left := by decide +kernel

private def box27689_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram40_run0 0 0 1 7 (-60505251435462) true).map Grid.toRows)
private def box27689_13_gram40_right : Option (Grid 12) := box27689_13_gram40_rightRows.map Grid.ofRows
private theorem box27689_13_gram40_right_eq : splitChild? row27689Orientation.signs box27689_13_gram40_run0 0 0 1 7 (-60505251435462) true = box27689_13_gram40_right := by decide +kernel

private def box27689_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram40_left.bind (run row27689Orientation.signs 32 0x43b9b387b394b083b0739043403143b9b7a8b387b394ba73b49043b9b7a8b387b394b083ba73b07390434031b49043b9b7a8b387b394ba73b073b490b7a8ba73b394b073b490b394b083b073904354714031b49043b9b387b39475a353714031b49075a3b083807343717031))).map Grid.toRows)
private def box27689_13_gram41_run0 : Option (Grid 12) := box27689_13_gram41_run0Rows.map Grid.ofRows
private theorem box27689_13_gram41_run0_eq : (box27689_13_gram40_left.bind (run row27689Orientation.signs 32 0x43b9b387b394b083b0739043403143b9b7a8b387b394ba73b49043b9b7a8b387b394b083ba73b07390434031b49043b9b7a8b387b394ba73b073b490b7a8ba73b394b073b490b394b083b073904354714031b49043b9b387b39475a353714031b49075a3b083807343717031)) = box27689_13_gram41_run0 := by decide +kernel

private def box27689_13_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram41_run0.bind (run row27689Orientation.signs 22 0x43b9b387b394b083b0739043403143b9b7a8b387b394ba73b49043b9b7a8b387b394b083ba73b07390434031))).map Grid.toRows)
private def box27689_13_gram41_run32 : Option (Grid 12) := box27689_13_gram41_run32Rows.map Grid.ofRows
private theorem box27689_13_gram41_run32_eq : (box27689_13_gram41_run0.bind (run row27689Orientation.signs 22 0x43b9b387b394b083b0739043403143b9b7a8b387b394ba73b49043b9b7a8b387b394b083ba73b07390434031)) = box27689_13_gram41_run32 := by decide +kernel

private theorem box27689_13_gram41_run : box27689_13_gram40_left.bind (run row27689Orientation.signs 54 0x43b9b387b394b083b0739043403143b9b7a8b387b394ba73b49043b9b7a8b387b394b083ba73b07390434031b49043b9b7a8b387b394ba73b073b490b7a8ba73b394b073b490b394b083b073904354714031b49043b9b387b39475a353714031b49075a3b083807343717031) = box27689_13_gram41_run32 :=
  run_from_eq row27689Orientation.signs 32 22 0x43b9b387b394b083b0739043403143b9b7a8b387b394ba73b49043b9b7a8b387b394b083ba73b07390434031b49043b9b7a8b387b394ba73b073b490b7a8ba73b394b073b490b394b083b073904354714031b49043b9b387b39475a353714031b49075a3b083807343717031 box27689_13_gram41_run0_eq (box27689_13_gram41_run32_eq)

private def box27689_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram41_run32 0 0 3 7 (48303408113334) false).map Grid.toRows)
private def box27689_13_gram41_left : Option (Grid 12) := box27689_13_gram41_leftRows.map Grid.ofRows
private theorem box27689_13_gram41_left_eq : splitChild? row27689Orientation.signs box27689_13_gram41_run32 0 0 3 7 (48303408113334) false = box27689_13_gram41_left := by decide +kernel

private def box27689_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram41_run32 0 0 3 7 (48303408113334) true).map Grid.toRows)
private def box27689_13_gram41_right : Option (Grid 12) := box27689_13_gram41_rightRows.map Grid.ofRows
private theorem box27689_13_gram41_right_eq : splitChild? row27689Orientation.signs box27689_13_gram41_run32 0 0 3 7 (48303408113334) true = box27689_13_gram41_right := by decide +kernel

private def box27689_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram41_left.bind (run row27689Orientation.signs 32 0x7352534132a043b9b38752b675a3b783b573b273a2735273a073b78154715341b490327043b9b387a387b394b19475a3b783b0838173807391439043537143717031b490))).map Grid.toRows)
private def box27689_13_gram42_run0 : Option (Grid 12) := box27689_13_gram42_run0Rows.map Grid.ofRows
private theorem box27689_13_gram42_run0_eq : (box27689_13_gram41_left.bind (run row27689Orientation.signs 32 0x7352534132a043b9b38752b675a3b783b573b273a2735273a073b78154715341b490327043b9b387a387b394b19475a3b783b0838173807391439043537143717031b490)) = box27689_13_gram42_run0 := by decide +kernel

private def box27689_13_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram42_run0.bind (run row27689Orientation.signs 2 0x73525341))).map Grid.toRows)
private def box27689_13_gram42_run32 : Option (Grid 12) := box27689_13_gram42_run32Rows.map Grid.ofRows
private theorem box27689_13_gram42_run32_eq : (box27689_13_gram42_run0.bind (run row27689Orientation.signs 2 0x73525341)) = box27689_13_gram42_run32 := by decide +kernel

private theorem box27689_13_gram42_run : box27689_13_gram41_left.bind (run row27689Orientation.signs 34 0x7352534132a043b9b38752b675a3b783b573b273a2735273a073b78154715341b490327043b9b387a387b394b19475a3b783b0838173807391439043537143717031b490) = box27689_13_gram42_run32 :=
  run_from_eq row27689Orientation.signs 32 2 0x7352534132a043b9b38752b675a3b783b573b273a2735273a073b78154715341b490327043b9b387a387b394b19475a3b783b0838173807391439043537143717031b490 box27689_13_gram42_run0_eq (box27689_13_gram42_run32_eq)

def box27689_13_gram42 : Tree 12 := .close 34 0x7352534132a043b9b38752b675a3b783b573b273a2735273a073b78154715341b490327043b9b387a387b394b19475a3b783b0838173807391439043537143717031b490
private theorem box27689_13_gram42_checked : box27689_13_gram42.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram41_left = true :=
  Tree.checkToFrom_close_eq box27689_13_gram42_run (by decide +kernel)

private def box27689_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram41_right.bind (run row27689Orientation.signs 27 0x7152753252b675a3b573b273537132a0b7a8b387b39475a352a3ba73a2732173a073b4903270b7a8a387b083ba738073904343717031))).map Grid.toRows)
private def box27689_13_gram43_run0 : Option (Grid 12) := box27689_13_gram43_run0Rows.map Grid.ofRows
private theorem box27689_13_gram43_run0_eq : (box27689_13_gram41_right.bind (run row27689Orientation.signs 27 0x7152753252b675a3b573b273537132a0b7a8b387b39475a352a3ba73a2732173a073b4903270b7a8a387b083ba738073904343717031)) = box27689_13_gram43_run0 := by decide +kernel

private theorem box27689_13_gram43_run : box27689_13_gram41_right.bind (run row27689Orientation.signs 27 0x7152753252b675a3b573b273537132a0b7a8b387b39475a352a3ba73a2732173a073b4903270b7a8a387b083ba738073904343717031) = box27689_13_gram43_run0 :=
  box27689_13_gram43_run0_eq

def box27689_13_gram43 : Tree 12 := .close 27 0x7152753252b675a3b573b273537132a0b7a8b387b39475a352a3ba73a2732173a073b4903270b7a8a387b083ba738073904343717031
private theorem box27689_13_gram43_checked : box27689_13_gram43.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram41_right = true :=
  Tree.checkToFrom_close_eq box27689_13_gram43_run (by decide +kernel)

def box27689_13_gram41 : Tree 12 := .split 54 0x43b9b387b394b083b0739043403143b9b7a8b387b394ba73b49043b9b7a8b387b394b083ba73b07390434031b49043b9b7a8b387b394ba73b073b490b7a8ba73b394b073b490b394b083b073904354714031b49043b9b387b39475a353714031b49075a3b083807343717031 3 7 (48303408113334) box27689_13_gram42 box27689_13_gram43
private theorem box27689_13_gram41_checked : box27689_13_gram41.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram40_left = true :=
  Tree.checkToFrom_split_eq box27689_13_gram41_run box27689_13_gram41_left_eq box27689_13_gram41_right_eq box27689_13_gram42_checked box27689_13_gram43_checked

private def box27689_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram40_right.bind (run row27689Orientation.signs 18 0xb0737051507354715371b39475a35371b49075a3b0735371403175a3b083807343717031))).map Grid.toRows)
private def box27689_13_gram44_run0 : Option (Grid 12) := box27689_13_gram44_run0Rows.map Grid.ofRows
private theorem box27689_13_gram44_run0_eq : (box27689_13_gram40_right.bind (run row27689Orientation.signs 18 0xb0737051507354715371b39475a35371b49075a3b0735371403175a3b083807343717031)) = box27689_13_gram44_run0 := by decide +kernel

private theorem box27689_13_gram44_run : box27689_13_gram40_right.bind (run row27689Orientation.signs 18 0xb0737051507354715371b39475a35371b49075a3b0735371403175a3b083807343717031) = box27689_13_gram44_run0 :=
  box27689_13_gram44_run0_eq

private def box27689_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram44_run0 0 0 3 7 (48303408113334) false).map Grid.toRows)
private def box27689_13_gram44_left : Option (Grid 12) := box27689_13_gram44_leftRows.map Grid.ofRows
private theorem box27689_13_gram44_left_eq : splitChild? row27689Orientation.signs box27689_13_gram44_run0 0 0 3 7 (48303408113334) false = box27689_13_gram44_left := by decide +kernel

private def box27689_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram44_run0 0 0 3 7 (48303408113334) true).map Grid.toRows)
private def box27689_13_gram44_right : Option (Grid 12) := box27689_13_gram44_rightRows.map Grid.ofRows
private theorem box27689_13_gram44_right_eq : splitChild? row27689Orientation.signs box27689_13_gram44_run0 0 0 3 7 (48303408113334) true = box27689_13_gram44_right := by decide +kernel

private def box27689_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram44_left.bind (run row27689Orientation.signs 24 0x52b6b573b2735273b7815371534132a043b9b387a387a087b39475a3a273b1738173a0738073537143717031b4903270))).map Grid.toRows)
private def box27689_13_gram45_run0 : Option (Grid 12) := box27689_13_gram45_run0Rows.map Grid.ofRows
private theorem box27689_13_gram45_run0_eq : (box27689_13_gram44_left.bind (run row27689Orientation.signs 24 0x52b6b573b2735273b7815371534132a043b9b387a387a087b39475a3a273b1738173a0738073537143717031b4903270)) = box27689_13_gram45_run0 := by decide +kernel

private theorem box27689_13_gram45_run : box27689_13_gram44_left.bind (run row27689Orientation.signs 24 0x52b6b573b2735273b7815371534132a043b9b387a387a087b39475a3a273b1738173a0738073537143717031b4903270) = box27689_13_gram45_run0 :=
  box27689_13_gram45_run0_eq

def box27689_13_gram45 : Tree 12 := .close 24 0x52b6b573b2735273b7815371534132a043b9b387a387a087b39475a3a273b1738173a0738073537143717031b4903270
private theorem box27689_13_gram45_checked : box27689_13_gram45.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram44_left = true :=
  Tree.checkToFrom_close_eq box27689_13_gram45_run (by decide +kernel)

private def box27689_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram44_right.bind (run row27689Orientation.signs 20 0x52b6b573b2735273537132a0b39475a3a273a07353717051b490327043a7b387a387b08380735073))).map Grid.toRows)
private def box27689_13_gram46_run0 : Option (Grid 12) := box27689_13_gram46_run0Rows.map Grid.ofRows
private theorem box27689_13_gram46_run0_eq : (box27689_13_gram44_right.bind (run row27689Orientation.signs 20 0x52b6b573b2735273537132a0b39475a3a273a07353717051b490327043a7b387a387b08380735073)) = box27689_13_gram46_run0 := by decide +kernel

private theorem box27689_13_gram46_run : box27689_13_gram44_right.bind (run row27689Orientation.signs 20 0x52b6b573b2735273537132a0b39475a3a273a07353717051b490327043a7b387a387b08380735073) = box27689_13_gram46_run0 :=
  box27689_13_gram46_run0_eq

def box27689_13_gram46 : Tree 12 := .close 20 0x52b6b573b2735273537132a0b39475a3a273a07353717051b490327043a7b387a387b08380735073
private theorem box27689_13_gram46_checked : box27689_13_gram46.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box27689_13_gram46_run (by decide +kernel)

def box27689_13_gram44 : Tree 12 := .split 18 0xb0737051507354715371b39475a35371b49075a3b0735371403175a3b083807343717031 3 7 (48303408113334) box27689_13_gram45 box27689_13_gram46
private theorem box27689_13_gram44_checked : box27689_13_gram44.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram40_right = true :=
  Tree.checkToFrom_split_eq box27689_13_gram44_run box27689_13_gram44_left_eq box27689_13_gram44_right_eq box27689_13_gram45_checked box27689_13_gram46_checked

def box27689_13_gram40 : Tree 12 := .split 1 0xa387 1 7 (-60505251435462) box27689_13_gram41 box27689_13_gram44
private theorem box27689_13_gram40_checked : box27689_13_gram40.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram38_right = true :=
  Tree.checkToFrom_split_eq box27689_13_gram40_run box27689_13_gram40_left_eq box27689_13_gram40_right_eq box27689_13_gram41_checked box27689_13_gram44_checked

def box27689_13_gram38 : Tree 12 := .split 6 0x4031437143a7a087a4717031 3 7 (42763526122912) box27689_13_gram39 box27689_13_gram40
private theorem box27689_13_gram38_checked : box27689_13_gram38.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram37_left = true :=
  Tree.checkToFrom_split_eq box27689_13_gram38_run box27689_13_gram38_left_eq box27689_13_gram38_right_eq box27689_13_gram39_checked box27689_13_gram40_checked

private def box27689_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram37_right.bind (run row27689Orientation.signs 32 0x97b42173b490213032109031213032109174917321732130321097b42173b4902130321075a3217397312130321021735371213032102130321040312130321043a7917475a3b0838073a4717031))).map Grid.toRows)
private def box27689_13_gram47_run0 : Option (Grid 12) := box27689_13_gram47_run0Rows.map Grid.ofRows
private theorem box27689_13_gram47_run0_eq : (box27689_13_gram37_right.bind (run row27689Orientation.signs 32 0x97b42173b490213032109031213032109174917321732130321097b42173b4902130321075a3217397312130321021735371213032102130321040312130321043a7917475a3b0838073a4717031)) = box27689_13_gram47_run0 := by decide +kernel

private def box27689_13_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram47_run0.bind (run row27689Orientation.signs 7 0x97b42173b4902130321090312130))).map Grid.toRows)
private def box27689_13_gram47_run32 : Option (Grid 12) := box27689_13_gram47_run32Rows.map Grid.ofRows
private theorem box27689_13_gram47_run32_eq : (box27689_13_gram47_run0.bind (run row27689Orientation.signs 7 0x97b42173b4902130321090312130)) = box27689_13_gram47_run32 := by decide +kernel

private theorem box27689_13_gram47_run : box27689_13_gram37_right.bind (run row27689Orientation.signs 39 0x97b42173b490213032109031213032109174917321732130321097b42173b4902130321075a3217397312130321021735371213032102130321040312130321043a7917475a3b0838073a4717031) = box27689_13_gram47_run32 :=
  run_from_eq row27689Orientation.signs 32 7 0x97b42173b490213032109031213032109174917321732130321097b42173b4902130321075a3217397312130321021735371213032102130321040312130321043a7917475a3b0838073a4717031 box27689_13_gram47_run0_eq (box27689_13_gram47_run32_eq)

private def box27689_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram47_run32 0 0 3 7 (42763526122912) false).map Grid.toRows)
private def box27689_13_gram47_left : Option (Grid 12) := box27689_13_gram47_leftRows.map Grid.ofRows
private theorem box27689_13_gram47_left_eq : splitChild? row27689Orientation.signs box27689_13_gram47_run32 0 0 3 7 (42763526122912) false = box27689_13_gram47_left := by decide +kernel

private def box27689_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram47_run32 0 0 3 7 (42763526122912) true).map Grid.toRows)
private def box27689_13_gram47_right : Option (Grid 12) := box27689_13_gram47_rightRows.map Grid.ofRows
private theorem box27689_13_gram47_right_eq : splitChild? row27689Orientation.signs box27689_13_gram47_run32 0 0 3 7 (42763526122912) true = box27689_13_gram47_right := by decide +kernel

private def box27689_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram47_left.bind (run row27689Orientation.signs 32 0x52b6b576b29475a392a3a973a273527342737632b57153714371b490a940321063b943b94297b387a087968597b4b1947194b18475a392a3b0837083a973987395738573a473a273927391732173a0738073b781a97186719571857153714371983197314231903170314031b4902130321043b943a7b387a387a18797b4b194b084a97475a3b783718391738173217380735371703121303210))).map Grid.toRows)
private def box27689_13_gram48_run0 : Option (Grid 12) := box27689_13_gram48_run0Rows.map Grid.ofRows
private theorem box27689_13_gram48_run0_eq : (box27689_13_gram47_left.bind (run row27689Orientation.signs 32 0x52b6b576b29475a392a3a973a273527342737632b57153714371b490a940321063b943b94297b387a087968597b4b1947194b18475a392a3b0837083a973987395738573a473a273927391732173a0738073b781a97186719571857153714371983197314231903170314031b4902130321043b943a7b387a387a18797b4b194b084a97475a3b783718391738173217380735371703121303210)) = box27689_13_gram48_run0 := by decide +kernel

private def box27689_13_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram48_run0.bind (run row27689Orientation.signs 32 0x52b6b576b29475a392a3a973a273527342737632b57153714371b490a940321063b943b94297b387a087968597b4b1947194b18475a392a3b0837083a973987395738573a473a273927391732173a0738073b781a97186719571))).map Grid.toRows)
private def box27689_13_gram48_run32 : Option (Grid 12) := box27689_13_gram48_run32Rows.map Grid.ofRows
private theorem box27689_13_gram48_run32_eq : (box27689_13_gram48_run0.bind (run row27689Orientation.signs 32 0x52b6b576b29475a392a3a973a273527342737632b57153714371b490a940321063b943b94297b387a087968597b4b1947194b18475a392a3b0837083a973987395738573a473a273927391732173a0738073b781a97186719571)) = box27689_13_gram48_run32 := by decide +kernel

private def box27689_13_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram48_run32.bind (run row27689Orientation.signs 13 0x52b6b576b29475a392a3a973a273527342737632b57153714371))).map Grid.toRows)
private def box27689_13_gram48_run64 : Option (Grid 12) := box27689_13_gram48_run64Rows.map Grid.ofRows
private theorem box27689_13_gram48_run64_eq : (box27689_13_gram48_run32.bind (run row27689Orientation.signs 13 0x52b6b576b29475a392a3a973a273527342737632b57153714371)) = box27689_13_gram48_run64 := by decide +kernel

private theorem box27689_13_gram48_run : box27689_13_gram47_left.bind (run row27689Orientation.signs 77 0x52b6b576b29475a392a3a973a273527342737632b57153714371b490a940321063b943b94297b387a087968597b4b1947194b18475a392a3b0837083a973987395738573a473a273927391732173a0738073b781a97186719571857153714371983197314231903170314031b4902130321043b943a7b387a387a18797b4b194b084a97475a3b783718391738173217380735371703121303210) = box27689_13_gram48_run64 :=
  run_from_eq row27689Orientation.signs 32 45 0x52b6b576b29475a392a3a973a273527342737632b57153714371b490a940321063b943b94297b387a087968597b4b1947194b18475a392a3b0837083a973987395738573a473a273927391732173a0738073b781a97186719571857153714371983197314231903170314031b4902130321043b943a7b387a387a18797b4b194b084a97475a3b783718391738173217380735371703121303210 box27689_13_gram48_run0_eq (run_from_eq row27689Orientation.signs 32 13 0x52b6b576b29475a392a3a973a273527342737632b57153714371b490a940321063b943b94297b387a087968597b4b1947194b18475a392a3b0837083a973987395738573a473a273927391732173a0738073b781a97186719571 box27689_13_gram48_run32_eq (box27689_13_gram48_run64_eq))

def box27689_13_gram48 : Tree 12 := .close 77 0x52b6b576b29475a392a3a973a273527342737632b57153714371b490a940321063b943b94297b387a087968597b4b1947194b18475a392a3b0837083a973987395738573a473a273927391732173a0738073b781a97186719571857153714371983197314231903170314031b4902130321043b943a7b387a387a18797b4b194b084a97475a3b783718391738173217380735371703121303210
private theorem box27689_13_gram48_checked : box27689_13_gram48.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram47_left = true :=
  Tree.checkToFrom_close_eq box27689_13_gram48_run (by decide +kernel)

private def box27689_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram47_right.bind (run row27689Orientation.signs 32 0x63b9b175b26597b49574917491732173b072b562615276329671b49063b952b6b26597b4b072b562615276329671b4902130321063b952b6b265b072b5626152763270329671973190312130321063b952b6b2659174b273527391732173b5626352615296715471973176212130321063b952b6b26597b4917475a3b573b273527391732173b56261525371b4902130321052b6b26597b475a3b573b27352732173b56253719031b4902130321052b6b265917475a3b573b273527391732173b562537190312130321052b6b26597b49174b573b273527391732173b4902130321052b697b475a3b573b2732173537190314031b4902130321043a7917475a391732173a471537140312130321075a3b083b173a173217386712130321043a7b387a387817321738073703121303210))).map Grid.toRows)
private def box27689_13_gram49_run0 : Option (Grid 12) := box27689_13_gram49_run0Rows.map Grid.ofRows
private theorem box27689_13_gram49_run0_eq : (box27689_13_gram47_right.bind (run row27689Orientation.signs 32 0x63b9b175b26597b49574917491732173b072b562615276329671b49063b952b6b26597b4b072b562615276329671b4902130321063b952b6b265b072b5626152763270329671973190312130321063b952b6b2659174b273527391732173b5626352615296715471973176212130321063b952b6b26597b4917475a3b573b273527391732173b56261525371b4902130321052b6b26597b475a3b573b27352732173b56253719031b4902130321052b6b265917475a3b573b273527391732173b562537190312130321052b6b26597b49174b573b273527391732173b4902130321052b697b475a3b573b2732173537190314031b4902130321043a7917475a391732173a471537140312130321075a3b083b173a173217386712130321043a7b387a387817321738073703121303210)) = box27689_13_gram49_run0 := by decide +kernel

private def box27689_13_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram49_run0.bind (run row27689Orientation.signs 32 0x63b9b175b26597b49574917491732173b072b562615276329671b49063b952b6b26597b4b072b562615276329671b4902130321063b952b6b265b072b5626152763270329671973190312130321063b952b6b2659174b273527391732173b5626352615296715471973176212130321063b952b6b26597b4917475a3b573b273527391732173b56261525371b4902130321052b6b26597b475a3b573b27352732173b56253719031b4902130321052b6b265917475a3b573b273527391732173b562537190312130321052b6b26597b49174b573b273527391732173b4902130321052b697b475a3b573b27321735371))).map Grid.toRows)
private def box27689_13_gram49_run32 : Option (Grid 12) := box27689_13_gram49_run32Rows.map Grid.ofRows
private theorem box27689_13_gram49_run32_eq : (box27689_13_gram49_run0.bind (run row27689Orientation.signs 32 0x63b9b175b26597b49574917491732173b072b562615276329671b49063b952b6b26597b4b072b562615276329671b4902130321063b952b6b265b072b5626152763270329671973190312130321063b952b6b2659174b273527391732173b5626352615296715471973176212130321063b952b6b26597b4917475a3b573b273527391732173b56261525371b4902130321052b6b26597b475a3b573b27352732173b56253719031b4902130321052b6b265917475a3b573b273527391732173b562537190312130321052b6b26597b49174b573b273527391732173b4902130321052b697b475a3b573b27321735371)) = box27689_13_gram49_run32 := by decide +kernel

private def box27689_13_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram49_run32.bind (run row27689Orientation.signs 32 0x63b9b175b26597b49574917491732173b072b562615276329671b49063b952b6b26597b4b072b562615276329671b4902130321063b952b6b265b072b5626152763270329671973190312130321063b952b6b2659174b273527391732173b5626352615296715471973176212130321063b952b6b26597b4917475a3b573b273527391732173b56261525371b4902130321052b6b26597b475a3b573b27352732173b56253719031b4902130321052b6))).map Grid.toRows)
private def box27689_13_gram49_run64 : Option (Grid 12) := box27689_13_gram49_run64Rows.map Grid.ofRows
private theorem box27689_13_gram49_run64_eq : (box27689_13_gram49_run32.bind (run row27689Orientation.signs 32 0x63b9b175b26597b49574917491732173b072b562615276329671b49063b952b6b26597b4b072b562615276329671b4902130321063b952b6b265b072b5626152763270329671973190312130321063b952b6b2659174b273527391732173b5626352615296715471973176212130321063b952b6b26597b4917475a3b573b273527391732173b56261525371b4902130321052b6b26597b475a3b573b27352732173b56253719031b4902130321052b6)) = box27689_13_gram49_run64 := by decide +kernel

private def box27689_13_gram49_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram49_run64.bind (run row27689Orientation.signs 32 0x63b9b175b26597b49574917491732173b072b562615276329671b49063b952b6b26597b4b072b562615276329671b4902130321063b952b6b265b072b5626152763270329671973190312130321063b952b6b2659174b273527391732173b56263526152967154719731762121303210))).map Grid.toRows)
private def box27689_13_gram49_run96 : Option (Grid 12) := box27689_13_gram49_run96Rows.map Grid.ofRows
private theorem box27689_13_gram49_run96_eq : (box27689_13_gram49_run64.bind (run row27689Orientation.signs 32 0x63b9b175b26597b49574917491732173b072b562615276329671b49063b952b6b26597b4b072b562615276329671b4902130321063b952b6b265b072b5626152763270329671973190312130321063b952b6b2659174b273527391732173b56263526152967154719731762121303210)) = box27689_13_gram49_run96 := by decide +kernel

private def box27689_13_gram49_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram49_run96.bind (run row27689Orientation.signs 24 0x63b9b175b26597b49574917491732173b072b562615276329671b49063b952b6b26597b4b072b562615276329671b490))).map Grid.toRows)
private def box27689_13_gram49_run128 : Option (Grid 12) := box27689_13_gram49_run128Rows.map Grid.ofRows
private theorem box27689_13_gram49_run128_eq : (box27689_13_gram49_run96.bind (run row27689Orientation.signs 24 0x63b9b175b26597b49574917491732173b072b562615276329671b49063b952b6b26597b4b072b562615276329671b490)) = box27689_13_gram49_run128 := by decide +kernel

private theorem box27689_13_gram49_run : box27689_13_gram47_right.bind (run row27689Orientation.signs 152 0x63b9b175b26597b49574917491732173b072b562615276329671b49063b952b6b26597b4b072b562615276329671b4902130321063b952b6b265b072b5626152763270329671973190312130321063b952b6b2659174b273527391732173b5626352615296715471973176212130321063b952b6b26597b4917475a3b573b273527391732173b56261525371b4902130321052b6b26597b475a3b573b27352732173b56253719031b4902130321052b6b265917475a3b573b273527391732173b562537190312130321052b6b26597b49174b573b273527391732173b4902130321052b697b475a3b573b2732173537190314031b4902130321043a7917475a391732173a471537140312130321075a3b083b173a173217386712130321043a7b387a387817321738073703121303210) = box27689_13_gram49_run128 :=
  run_from_eq row27689Orientation.signs 32 120 0x63b9b175b26597b49574917491732173b072b562615276329671b49063b952b6b26597b4b072b562615276329671b4902130321063b952b6b265b072b5626152763270329671973190312130321063b952b6b2659174b273527391732173b5626352615296715471973176212130321063b952b6b26597b4917475a3b573b273527391732173b56261525371b4902130321052b6b26597b475a3b573b27352732173b56253719031b4902130321052b6b265917475a3b573b273527391732173b562537190312130321052b6b26597b49174b573b273527391732173b4902130321052b697b475a3b573b2732173537190314031b4902130321043a7917475a391732173a471537140312130321075a3b083b173a173217386712130321043a7b387a387817321738073703121303210 box27689_13_gram49_run0_eq (run_from_eq row27689Orientation.signs 32 88 0x63b9b175b26597b49574917491732173b072b562615276329671b49063b952b6b26597b4b072b562615276329671b4902130321063b952b6b265b072b5626152763270329671973190312130321063b952b6b2659174b273527391732173b5626352615296715471973176212130321063b952b6b26597b4917475a3b573b273527391732173b56261525371b4902130321052b6b26597b475a3b573b27352732173b56253719031b4902130321052b6b265917475a3b573b273527391732173b562537190312130321052b6b26597b49174b573b273527391732173b4902130321052b697b475a3b573b27321735371 box27689_13_gram49_run32_eq (run_from_eq row27689Orientation.signs 32 56 0x63b9b175b26597b49574917491732173b072b562615276329671b49063b952b6b26597b4b072b562615276329671b4902130321063b952b6b265b072b5626152763270329671973190312130321063b952b6b2659174b273527391732173b5626352615296715471973176212130321063b952b6b26597b4917475a3b573b273527391732173b56261525371b4902130321052b6b26597b475a3b573b27352732173b56253719031b4902130321052b6 box27689_13_gram49_run64_eq (run_from_eq row27689Orientation.signs 32 24 0x63b9b175b26597b49574917491732173b072b562615276329671b49063b952b6b26597b4b072b562615276329671b4902130321063b952b6b265b072b5626152763270329671973190312130321063b952b6b2659174b273527391732173b56263526152967154719731762121303210 box27689_13_gram49_run96_eq (box27689_13_gram49_run128_eq))))

private def box27689_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram49_run128 0 0 1 7 (-38623278546706) false).map Grid.toRows)
private def box27689_13_gram49_left : Option (Grid 12) := box27689_13_gram49_leftRows.map Grid.ofRows
private theorem box27689_13_gram49_left_eq : splitChild? row27689Orientation.signs box27689_13_gram49_run128 0 0 1 7 (-38623278546706) false = box27689_13_gram49_left := by decide +kernel

private def box27689_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_13_gram49_run128 0 0 1 7 (-38623278546706) true).map Grid.toRows)
private def box27689_13_gram49_right : Option (Grid 12) := box27689_13_gram49_rightRows.map Grid.ofRows
private theorem box27689_13_gram49_right_eq : splitChild? row27689Orientation.signs box27689_13_gram49_run128 0 0 1 7 (-38623278546706) true = box27689_13_gram49_right := by decide +kernel

private def box27689_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram49_left.bind (run row27689Orientation.signs 32 0x7652753276b1b781537161b0b16061b752b6b1766175b06475a3b0836083b573b2735273b173637260727632753286b176b1b3715371b761321064b763b752b6b576b176617575a321737632753276b164b15371321063b952b6648561759673b5738573b27352732173b56263527632753286b19671547153719731321063b952b66175b26597b4917475a3b573b273527391732173b562763275329671537197317621b490321063b952b66175b26597b4917475a3b5735273917381732173b072b562763296715371973190317031b4903210))).map Grid.toRows)
private def box27689_13_gram50_run0 : Option (Grid 12) := box27689_13_gram50_run0Rows.map Grid.ofRows
private theorem box27689_13_gram50_run0_eq : (box27689_13_gram49_left.bind (run row27689Orientation.signs 32 0x7652753276b1b781537161b0b16061b752b6b1766175b06475a3b0836083b573b2735273b173637260727632753286b176b1b3715371b761321064b763b752b6b576b176617575a321737632753276b164b15371321063b952b6648561759673b5738573b27352732173b56263527632753286b19671547153719731321063b952b66175b26597b4917475a3b573b273527391732173b562763275329671537197317621b490321063b952b66175b26597b4917475a3b5735273917381732173b072b562763296715371973190317031b4903210)) = box27689_13_gram50_run0 := by decide +kernel

private def box27689_13_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram50_run0.bind (run row27689Orientation.signs 32 0x7652753276b1b781537161b0b16061b752b6b1766175b06475a3b0836083b573b2735273b173637260727632753286b176b1b3715371b761321064b763b752b6b576b176617575a321737632753276b164b15371321063b952b6648561759673b5738573b27352732173b56263527632753286b19671547153719731321063b952b66175b26597b4917475a3b573b27352739173))).map Grid.toRows)
private def box27689_13_gram50_run32 : Option (Grid 12) := box27689_13_gram50_run32Rows.map Grid.ofRows
private theorem box27689_13_gram50_run32_eq : (box27689_13_gram50_run0.bind (run row27689Orientation.signs 32 0x7652753276b1b781537161b0b16061b752b6b1766175b06475a3b0836083b573b2735273b173637260727632753286b176b1b3715371b761321064b763b752b6b576b176617575a321737632753276b164b15371321063b952b6648561759673b5738573b27352732173b56263527632753286b19671547153719731321063b952b66175b26597b4917475a3b573b27352739173)) = box27689_13_gram50_run32 := by decide +kernel

private def box27689_13_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram50_run32.bind (run row27689Orientation.signs 32 0x7652753276b1b781537161b0b16061b752b6b1766175b06475a3b0836083b573b2735273b173637260727632753286b176b1b3715371b761321064b763b752b6b576b176617575a321737632753276b164b15371))).map Grid.toRows)
private def box27689_13_gram50_run64 : Option (Grid 12) := box27689_13_gram50_run64Rows.map Grid.ofRows
private theorem box27689_13_gram50_run64_eq : (box27689_13_gram50_run32.bind (run row27689Orientation.signs 32 0x7652753276b1b781537161b0b16061b752b6b1766175b06475a3b0836083b573b2735273b173637260727632753286b176b1b3715371b761321064b763b752b6b576b176617575a321737632753276b164b15371)) = box27689_13_gram50_run64 := by decide +kernel

private def box27689_13_gram50_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram50_run64.bind (run row27689Orientation.signs 10 0x7652753276b1b781537161b0b16061b752b6b176))).map Grid.toRows)
private def box27689_13_gram50_run96 : Option (Grid 12) := box27689_13_gram50_run96Rows.map Grid.ofRows
private theorem box27689_13_gram50_run96_eq : (box27689_13_gram50_run64.bind (run row27689Orientation.signs 10 0x7652753276b1b781537161b0b16061b752b6b176)) = box27689_13_gram50_run96 := by decide +kernel

private theorem box27689_13_gram50_run : box27689_13_gram49_left.bind (run row27689Orientation.signs 106 0x7652753276b1b781537161b0b16061b752b6b1766175b06475a3b0836083b573b2735273b173637260727632753286b176b1b3715371b761321064b763b752b6b576b176617575a321737632753276b164b15371321063b952b6648561759673b5738573b27352732173b56263527632753286b19671547153719731321063b952b66175b26597b4917475a3b573b273527391732173b562763275329671537197317621b490321063b952b66175b26597b4917475a3b5735273917381732173b072b562763296715371973190317031b4903210) = box27689_13_gram50_run96 :=
  run_from_eq row27689Orientation.signs 32 74 0x7652753276b1b781537161b0b16061b752b6b1766175b06475a3b0836083b573b2735273b173637260727632753286b176b1b3715371b761321064b763b752b6b576b176617575a321737632753276b164b15371321063b952b6648561759673b5738573b27352732173b56263527632753286b19671547153719731321063b952b66175b26597b4917475a3b573b273527391732173b562763275329671537197317621b490321063b952b66175b26597b4917475a3b5735273917381732173b072b562763296715371973190317031b4903210 box27689_13_gram50_run0_eq (run_from_eq row27689Orientation.signs 32 42 0x7652753276b1b781537161b0b16061b752b6b1766175b06475a3b0836083b573b2735273b173637260727632753286b176b1b3715371b761321064b763b752b6b576b176617575a321737632753276b164b15371321063b952b6648561759673b5738573b27352732173b56263527632753286b19671547153719731321063b952b66175b26597b4917475a3b573b27352739173 box27689_13_gram50_run32_eq (run_from_eq row27689Orientation.signs 32 10 0x7652753276b1b781537161b0b16061b752b6b1766175b06475a3b0836083b573b2735273b173637260727632753286b176b1b3715371b761321064b763b752b6b576b176617575a321737632753276b164b15371 box27689_13_gram50_run64_eq (box27689_13_gram50_run96_eq)))

def box27689_13_gram50 : Tree 12 := .close 106 0x7652753276b1b781537161b0b16061b752b6b1766175b06475a3b0836083b573b2735273b173637260727632753286b176b1b3715371b761321064b763b752b6b576b176617575a321737632753276b164b15371321063b952b6648561759673b5738573b27352732173b56263527632753286b19671547153719731321063b952b66175b26597b4917475a3b573b273527391732173b562763275329671537197317621b490321063b952b66175b26597b4917475a3b5735273917381732173b072b562763296715371973190317031b4903210
private theorem box27689_13_gram50_checked : box27689_13_gram50.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram49_left = true :=
  Tree.checkToFrom_close_eq box27689_13_gram50_run (by decide +kernel)

private def box27689_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram49_right.bind (run row27689Orientation.signs 32 0x21b6b1766175b794719475a3b193b27376327532b371537197312130321063b952b6968571949574b174917475a39873b573957385739173217386b195718571547153719741))).map Grid.toRows)
private def box27689_13_gram51_run0 : Option (Grid 12) := box27689_13_gram51_run0Rows.map Grid.ofRows
private theorem box27689_13_gram51_run0_eq : (box27689_13_gram49_right.bind (run row27689Orientation.signs 32 0x21b6b1766175b794719475a3b193b27376327532b371537197312130321063b952b6968571949574b174917475a39873b573957385739173217386b195718571547153719741)) = box27689_13_gram51_run0 := by decide +kernel

private def box27689_13_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_13_gram51_run0.bind (run row27689Orientation.signs 3 0x21b6b1766175))).map Grid.toRows)
private def box27689_13_gram51_run32 : Option (Grid 12) := box27689_13_gram51_run32Rows.map Grid.ofRows
private theorem box27689_13_gram51_run32_eq : (box27689_13_gram51_run0.bind (run row27689Orientation.signs 3 0x21b6b1766175)) = box27689_13_gram51_run32 := by decide +kernel

private theorem box27689_13_gram51_run : box27689_13_gram49_right.bind (run row27689Orientation.signs 35 0x21b6b1766175b794719475a3b193b27376327532b371537197312130321063b952b6968571949574b174917475a39873b573957385739173217386b195718571547153719741) = box27689_13_gram51_run32 :=
  run_from_eq row27689Orientation.signs 32 3 0x21b6b1766175b794719475a3b193b27376327532b371537197312130321063b952b6968571949574b174917475a39873b573957385739173217386b195718571547153719741 box27689_13_gram51_run0_eq (box27689_13_gram51_run32_eq)

def box27689_13_gram51 : Tree 12 := .close 35 0x21b6b1766175b794719475a3b193b27376327532b371537197312130321063b952b6968571949574b174917475a39873b573957385739173217386b195718571547153719741
private theorem box27689_13_gram51_checked : box27689_13_gram51.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram49_right = true :=
  Tree.checkToFrom_close_eq box27689_13_gram51_run (by decide +kernel)

def box27689_13_gram49 : Tree 12 := .split 152 0x63b9b175b26597b49574917491732173b072b562615276329671b49063b952b6b26597b4b072b562615276329671b4902130321063b952b6b265b072b5626152763270329671973190312130321063b952b6b2659174b273527391732173b5626352615296715471973176212130321063b952b6b26597b4917475a3b573b273527391732173b56261525371b4902130321052b6b26597b475a3b573b27352732173b56253719031b4902130321052b6b265917475a3b573b273527391732173b562537190312130321052b6b26597b49174b573b273527391732173b4902130321052b697b475a3b573b2732173537190314031b4902130321043a7917475a391732173a471537140312130321075a3b083b173a173217386712130321043a7b387a387817321738073703121303210 1 7 (-38623278546706) box27689_13_gram50 box27689_13_gram51
private theorem box27689_13_gram49_checked : box27689_13_gram49.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram47_right = true :=
  Tree.checkToFrom_split_eq box27689_13_gram49_run box27689_13_gram49_left_eq box27689_13_gram49_right_eq box27689_13_gram50_checked box27689_13_gram51_checked

def box27689_13_gram47 : Tree 12 := .split 39 0x97b42173b490213032109031213032109174917321732130321097b42173b4902130321075a3217397312130321021735371213032102130321040312130321043a7917475a3b0838073a4717031 3 7 (42763526122912) box27689_13_gram48 box27689_13_gram49
private theorem box27689_13_gram47_checked : box27689_13_gram47.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram37_right = true :=
  Tree.checkToFrom_split_eq box27689_13_gram47_run box27689_13_gram47_left_eq box27689_13_gram47_right_eq box27689_13_gram48_checked box27689_13_gram49_checked

def box27689_13_gram37 : Tree 12 := .split 2 0x43b9b387 1 7 (-49564264991084) box27689_13_gram38 box27689_13_gram47
theorem box27689_13_gram37_checked : box27689_13_gram37.checkToFrom row27689Orientation.signs (fun _ => false) box27689_13_gram36_left = true :=
  Tree.checkToFrom_split_eq box27689_13_gram37_run box27689_13_gram37_left_eq box27689_13_gram37_right_eq box27689_13_gram38_checked box27689_13_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
