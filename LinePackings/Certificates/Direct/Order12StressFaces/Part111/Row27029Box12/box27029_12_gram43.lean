module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box12.Bounds

/-! # Gram checks for row 27029 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27029_12_gram43_run : box27029_12_gram19_right.bind (run row27029Orientation.signs 0 0x0) = box27029_12_gram19_right :=
  run_from_zero row27029Orientation.signs 0 box27029_12_gram19_right

private def box27029_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram19_right 0 0 1 11 (104426725544245) false).map Grid.toRows)
private def box27029_12_gram43_left : Option (Grid 12) := box27029_12_gram43_leftRows.map Grid.ofRows
private theorem box27029_12_gram43_left_eq : splitChild? row27029Orientation.signs box27029_12_gram19_right 0 0 1 11 (104426725544245) false = box27029_12_gram43_left := by decide +kernel

private def box27029_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram19_right 0 0 1 11 (104426725544245) true).map Grid.toRows)
private def box27029_12_gram43_right : Option (Grid 12) := box27029_12_gram43_rightRows.map Grid.ofRows
private theorem box27029_12_gram43_right_eq : splitChild? row27029Orientation.signs box27029_12_gram19_right 0 0 1 11 (104426725544245) true = box27029_12_gram43_right := by decide +kernel

private def box27029_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram43_left.bind (run row27029Orientation.signs 20 0xb051502121b0b251b051502121b0b251b051502121b0b210b031b041b431a1b5b253b751b451b051))).map Grid.toRows)
private def box27029_12_gram44_run0 : Option (Grid 12) := box27029_12_gram44_run0Rows.map Grid.ofRows
private theorem box27029_12_gram44_run0_eq : (box27029_12_gram43_left.bind (run row27029Orientation.signs 20 0xb051502121b0b251b051502121b0b251b051502121b0b210b031b041b431a1b5b253b751b451b051)) = box27029_12_gram44_run0 := by decide +kernel

private theorem box27029_12_gram44_run : box27029_12_gram43_left.bind (run row27029Orientation.signs 20 0xb051502121b0b251b051502121b0b251b051502121b0b210b031b041b431a1b5b253b751b451b051) = box27029_12_gram44_run0 :=
  box27029_12_gram44_run0_eq

private def box27029_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram44_run0 0 0 3 11 (-44204406539928) false).map Grid.toRows)
private def box27029_12_gram44_left : Option (Grid 12) := box27029_12_gram44_leftRows.map Grid.ofRows
private theorem box27029_12_gram44_left_eq : splitChild? row27029Orientation.signs box27029_12_gram44_run0 0 0 3 11 (-44204406539928) false = box27029_12_gram44_left := by decide +kernel

private def box27029_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram44_run0 0 0 3 11 (-44204406539928) true).map Grid.toRows)
private def box27029_12_gram44_right : Option (Grid 12) := box27029_12_gram44_rightRows.map Grid.ofRows
private theorem box27029_12_gram44_right_eq : splitChild? row27029Orientation.signs box27029_12_gram44_run0 0 0 3 11 (-44204406539928) true = box27029_12_gram44_right := by decide +kernel

private def box27029_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram44_left.bind (run row27029Orientation.signs 1 0x81b3))).map Grid.toRows)
private def box27029_12_gram45_run0 : Option (Grid 12) := box27029_12_gram45_run0Rows.map Grid.ofRows
private theorem box27029_12_gram45_run0_eq : (box27029_12_gram44_left.bind (run row27029Orientation.signs 1 0x81b3)) = box27029_12_gram45_run0 := by decide +kernel

private theorem box27029_12_gram45_run : box27029_12_gram44_left.bind (run row27029Orientation.signs 1 0x81b3) = box27029_12_gram45_run0 :=
  box27029_12_gram45_run0_eq

private def box27029_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram45_run0 0 0 1 11 (94010343105805) false).map Grid.toRows)
private def box27029_12_gram45_left : Option (Grid 12) := box27029_12_gram45_leftRows.map Grid.ofRows
private theorem box27029_12_gram45_left_eq : splitChild? row27029Orientation.signs box27029_12_gram45_run0 0 0 1 11 (94010343105805) false = box27029_12_gram45_left := by decide +kernel

private def box27029_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram45_run0 0 0 1 11 (94010343105805) true).map Grid.toRows)
private def box27029_12_gram45_right : Option (Grid 12) := box27029_12_gram45_rightRows.map Grid.ofRows
private theorem box27029_12_gram45_right_eq : splitChild? row27029Orientation.signs box27029_12_gram45_run0 0 0 1 11 (94010343105805) true = box27029_12_gram45_right := by decide +kernel

private def box27029_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram45_left.bind (run row27029Orientation.signs 25 0x92b69254b9a395a3a3b14251423121b042305410b2105210321095baa3b8a3b5a1b5ba7593b453b150b1b781b751b431b031))).map Grid.toRows)
private def box27029_12_gram46_run0 : Option (Grid 12) := box27029_12_gram46_run0Rows.map Grid.ofRows
private theorem box27029_12_gram46_run0_eq : (box27029_12_gram45_left.bind (run row27029Orientation.signs 25 0x92b69254b9a395a3a3b14251423121b042305410b2105210321095baa3b8a3b5a1b5ba7593b453b150b1b781b751b431b031)) = box27029_12_gram46_run0 := by decide +kernel

private theorem box27029_12_gram46_run : box27029_12_gram45_left.bind (run row27029Orientation.signs 25 0x92b69254b9a395a3a3b14251423121b042305410b2105210321095baa3b8a3b5a1b5ba7593b453b150b1b781b751b431b031) = box27029_12_gram46_run0 :=
  box27029_12_gram46_run0_eq

def box27029_12_gram46 : Tree 12 := .close 25 0x92b69254b9a395a3a3b14251423121b042305410b2105210321095baa3b8a3b5a1b5ba7593b453b150b1b781b751b431b031
private theorem box27029_12_gram46_checked : box27029_12_gram46.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram45_left = true :=
  Tree.checkToFrom_close_eq box27029_12_gram46_run (by decide +kernel)

private def box27029_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram45_right.bind (run row27029Orientation.signs 32 0xb492b962b9424230321092b6b2964295329593549254b9a395a3423121b05410321095ba92b642b693b4b9a3b953a3b1a3b8ba75a17593b4b953b781b251a3b7a3b573b571b593b4b953b781425121b0b21064a9a4b893b484b381b353b150b1b431b031))).map Grid.toRows)
private def box27029_12_gram47_run0 : Option (Grid 12) := box27029_12_gram47_run0Rows.map Grid.ofRows
private theorem box27029_12_gram47_run0_eq : (box27029_12_gram45_right.bind (run row27029Orientation.signs 32 0xb492b962b9424230321092b6b2964295329593549254b9a395a3423121b05410321095ba92b642b693b4b9a3b953a3b1a3b8ba75a17593b4b953b781b251a3b7a3b573b571b593b4b953b781425121b0b21064a9a4b893b484b381b353b150b1b431b031)) = box27029_12_gram47_run0 := by decide +kernel

private def box27029_12_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram47_run0.bind (run row27029Orientation.signs 18 0xb492b962b9424230321092b6b2964295329593549254b9a395a3423121b05410321095ba))).map Grid.toRows)
private def box27029_12_gram47_run32 : Option (Grid 12) := box27029_12_gram47_run32Rows.map Grid.ofRows
private theorem box27029_12_gram47_run32_eq : (box27029_12_gram47_run0.bind (run row27029Orientation.signs 18 0xb492b962b9424230321092b6b2964295329593549254b9a395a3423121b05410321095ba)) = box27029_12_gram47_run32 := by decide +kernel

private theorem box27029_12_gram47_run : box27029_12_gram45_right.bind (run row27029Orientation.signs 50 0xb492b962b9424230321092b6b2964295329593549254b9a395a3423121b05410321095ba92b642b693b4b9a3b953a3b1a3b8ba75a17593b4b953b781b251a3b7a3b573b571b593b4b953b781425121b0b21064a9a4b893b484b381b353b150b1b431b031) = box27029_12_gram47_run32 :=
  run_from_eq row27029Orientation.signs 32 18 0xb492b962b9424230321092b6b2964295329593549254b9a395a3423121b05410321095ba92b642b693b4b9a3b953a3b1a3b8ba75a17593b4b953b781b251a3b7a3b573b571b593b4b953b781425121b0b21064a9a4b893b484b381b353b150b1b431b031 box27029_12_gram47_run0_eq (box27029_12_gram47_run32_eq)

def box27029_12_gram47 : Tree 12 := .close 50 0xb492b962b9424230321092b6b2964295329593549254b9a395a3423121b05410321095ba92b642b693b4b9a3b953a3b1a3b8ba75a17593b4b953b781b251a3b7a3b573b571b593b4b953b781425121b0b21064a9a4b893b484b381b353b150b1b431b031
private theorem box27029_12_gram47_checked : box27029_12_gram47.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram45_right = true :=
  Tree.checkToFrom_close_eq box27029_12_gram47_run (by decide +kernel)

def box27029_12_gram45 : Tree 12 := .split 1 0x81b3 1 11 (94010343105805) box27029_12_gram46 box27029_12_gram47
private theorem box27029_12_gram45_checked : box27029_12_gram45.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram44_left = true :=
  Tree.checkToFrom_split_eq box27029_12_gram45_run box27029_12_gram45_left_eq box27029_12_gram45_right_eq box27029_12_gram46_checked box27029_12_gram47_checked

private def box27029_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram44_right.bind (run row27029Orientation.signs 32 0x4296925464b3635242312130321095ba64a942a992b6ba75a475a6b365b3a2539253b943a3826352a3b132b18271b251b7217421a28042302130541053103210a3b8a3b773b571b574a5ba75935465b382b3a08232b18271b251a0514231b721502142302130632054105310321095baa28782b3b9438143804373b132b1b251502165b021b0b210321093b463b484b380b3605250b1b251b051b431b031502121b0))).map Grid.toRows)
private def box27029_12_gram48_run0 : Option (Grid 12) := box27029_12_gram48_run0Rows.map Grid.ofRows
private theorem box27029_12_gram48_run0_eq : (box27029_12_gram44_right.bind (run row27029Orientation.signs 32 0x4296925464b3635242312130321095ba64a942a992b6ba75a475a6b365b3a2539253b943a3826352a3b132b18271b251b7217421a28042302130541053103210a3b8a3b773b571b574a5ba75935465b382b3a08232b18271b251a0514231b721502142302130632054105310321095baa28782b3b9438143804373b132b1b251502165b021b0b210321093b463b484b380b3605250b1b251b051b431b031502121b0)) = box27029_12_gram48_run0 := by decide +kernel

private def box27029_12_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram48_run0.bind (run row27029Orientation.signs 32 0x4296925464b3635242312130321095ba64a942a992b6ba75a475a6b365b3a2539253b943a3826352a3b132b18271b251b7217421a28042302130541053103210a3b8a3b773b571b574a5ba75935465b382b3a08232b18271b251a0514231b7215021))).map Grid.toRows)
private def box27029_12_gram48_run32 : Option (Grid 12) := box27029_12_gram48_run32Rows.map Grid.ofRows
private theorem box27029_12_gram48_run32_eq : (box27029_12_gram48_run0.bind (run row27029Orientation.signs 32 0x4296925464b3635242312130321095ba64a942a992b6ba75a475a6b365b3a2539253b943a3826352a3b132b18271b251b7217421a28042302130541053103210a3b8a3b773b571b574a5ba75935465b382b3a08232b18271b251a0514231b7215021)) = box27029_12_gram48_run32 := by decide +kernel

private def box27029_12_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram48_run32.bind (run row27029Orientation.signs 17 0x4296925464b3635242312130321095ba64a942a992b6ba75a475a6b365b3a2539253))).map Grid.toRows)
private def box27029_12_gram48_run64 : Option (Grid 12) := box27029_12_gram48_run64Rows.map Grid.ofRows
private theorem box27029_12_gram48_run64_eq : (box27029_12_gram48_run32.bind (run row27029Orientation.signs 17 0x4296925464b3635242312130321095ba64a942a992b6ba75a475a6b365b3a2539253)) = box27029_12_gram48_run64 := by decide +kernel

private theorem box27029_12_gram48_run : box27029_12_gram44_right.bind (run row27029Orientation.signs 81 0x4296925464b3635242312130321095ba64a942a992b6ba75a475a6b365b3a2539253b943a3826352a3b132b18271b251b7217421a28042302130541053103210a3b8a3b773b571b574a5ba75935465b382b3a08232b18271b251a0514231b721502142302130632054105310321095baa28782b3b9438143804373b132b1b251502165b021b0b210321093b463b484b380b3605250b1b251b051b431b031502121b0) = box27029_12_gram48_run64 :=
  run_from_eq row27029Orientation.signs 32 49 0x4296925464b3635242312130321095ba64a942a992b6ba75a475a6b365b3a2539253b943a3826352a3b132b18271b251b7217421a28042302130541053103210a3b8a3b773b571b574a5ba75935465b382b3a08232b18271b251a0514231b721502142302130632054105310321095baa28782b3b9438143804373b132b1b251502165b021b0b210321093b463b484b380b3605250b1b251b051b431b031502121b0 box27029_12_gram48_run0_eq (run_from_eq row27029Orientation.signs 32 17 0x4296925464b3635242312130321095ba64a942a992b6ba75a475a6b365b3a2539253b943a3826352a3b132b18271b251b7217421a28042302130541053103210a3b8a3b773b571b574a5ba75935465b382b3a08232b18271b251a0514231b7215021 box27029_12_gram48_run32_eq (box27029_12_gram48_run64_eq))

def box27029_12_gram48 : Tree 12 := .close 81 0x4296925464b3635242312130321095ba64a942a992b6ba75a475a6b365b3a2539253b943a3826352a3b132b18271b251b7217421a28042302130541053103210a3b8a3b773b571b574a5ba75935465b382b3a08232b18271b251a0514231b721502142302130632054105310321095baa28782b3b9438143804373b132b1b251502165b021b0b210321093b463b484b380b3605250b1b251b051b431b031502121b0
private theorem box27029_12_gram48_checked : box27029_12_gram48.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram44_right = true :=
  Tree.checkToFrom_close_eq box27029_12_gram48_run (by decide +kernel)

def box27029_12_gram44 : Tree 12 := .split 20 0xb051502121b0b251b051502121b0b251b051502121b0b210b031b041b431a1b5b253b751b451b051 3 11 (-44204406539928) box27029_12_gram45 box27029_12_gram48
private theorem box27029_12_gram44_checked : box27029_12_gram44.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram43_left = true :=
  Tree.checkToFrom_split_eq box27029_12_gram44_run box27029_12_gram44_left_eq box27029_12_gram44_right_eq box27029_12_gram45_checked box27029_12_gram48_checked

private def box27029_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram43_right.bind (run row27029Orientation.signs 2 0xb451b051))).map Grid.toRows)
private def box27029_12_gram49_run0 : Option (Grid 12) := box27029_12_gram49_run0Rows.map Grid.ofRows
private theorem box27029_12_gram49_run0_eq : (box27029_12_gram43_right.bind (run row27029Orientation.signs 2 0xb451b051)) = box27029_12_gram49_run0 := by decide +kernel

private theorem box27029_12_gram49_run : box27029_12_gram43_right.bind (run row27029Orientation.signs 2 0xb451b051) = box27029_12_gram49_run0 :=
  box27029_12_gram49_run0_eq

private def box27029_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram49_run0 0 0 3 11 (-44204406539928) false).map Grid.toRows)
private def box27029_12_gram49_left : Option (Grid 12) := box27029_12_gram49_leftRows.map Grid.ofRows
private theorem box27029_12_gram49_left_eq : splitChild? row27029Orientation.signs box27029_12_gram49_run0 0 0 3 11 (-44204406539928) false = box27029_12_gram49_left := by decide +kernel

private def box27029_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram49_run0 0 0 3 11 (-44204406539928) true).map Grid.toRows)
private def box27029_12_gram49_right : Option (Grid 12) := box27029_12_gram49_rightRows.map Grid.ofRows
private theorem box27029_12_gram49_right_eq : splitChild? row27029Orientation.signs box27029_12_gram49_run0 0 0 3 11 (-44204406539928) true = box27029_12_gram49_right := by decide +kernel

private def box27029_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram49_left.bind (run row27029Orientation.signs 4 0xb451543182b353b1))).map Grid.toRows)
private def box27029_12_gram50_run0 : Option (Grid 12) := box27029_12_gram50_run0Rows.map Grid.ofRows
private theorem box27029_12_gram50_run0_eq : (box27029_12_gram49_left.bind (run row27029Orientation.signs 4 0xb451543182b353b1)) = box27029_12_gram50_run0 := by decide +kernel

private theorem box27029_12_gram50_run : box27029_12_gram49_left.bind (run row27029Orientation.signs 4 0xb451543182b353b1) = box27029_12_gram50_run0 :=
  box27029_12_gram50_run0_eq

private def box27029_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram50_run0 0 0 1 11 (114843107982684) false).map Grid.toRows)
private def box27029_12_gram50_left : Option (Grid 12) := box27029_12_gram50_leftRows.map Grid.ofRows
private theorem box27029_12_gram50_left_eq : splitChild? row27029Orientation.signs box27029_12_gram50_run0 0 0 1 11 (114843107982684) false = box27029_12_gram50_left := by decide +kernel

private def box27029_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram50_run0 0 0 1 11 (114843107982684) true).map Grid.toRows)
private def box27029_12_gram50_right : Option (Grid 12) := box27029_12_gram50_rightRows.map Grid.ofRows
private theorem box27029_12_gram50_right_eq : splitChild? row27029Orientation.signs box27029_12_gram50_run0 0 0 1 11 (114843107982684) true = box27029_12_gram50_right := by decide +kernel

private def box27029_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram50_left.bind (run row27029Orientation.signs 25 0x95baa4b8a3b8ba75b7818271a3b571b5ba7585b1b78181b385438143804321b084b34283b253605284b154b153b1b431b031))).map Grid.toRows)
private def box27029_12_gram51_run0 : Option (Grid 12) := box27029_12_gram51_run0Rows.map Grid.ofRows
private theorem box27029_12_gram51_run0_eq : (box27029_12_gram50_left.bind (run row27029Orientation.signs 25 0x95baa4b8a3b8ba75b7818271a3b571b5ba7585b1b78181b385438143804321b084b34283b253605284b154b153b1b431b031)) = box27029_12_gram51_run0 := by decide +kernel

private theorem box27029_12_gram51_run : box27029_12_gram50_left.bind (run row27029Orientation.signs 25 0x95baa4b8a3b8ba75b7818271a3b571b5ba7585b1b78181b385438143804321b084b34283b253605284b154b153b1b431b031) = box27029_12_gram51_run0 :=
  box27029_12_gram51_run0_eq

private def box27029_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram51_run0 0 0 3 11 (-53012529067663) false).map Grid.toRows)
private def box27029_12_gram51_left : Option (Grid 12) := box27029_12_gram51_leftRows.map Grid.ofRows
private theorem box27029_12_gram51_left_eq : splitChild? row27029Orientation.signs box27029_12_gram51_run0 0 0 3 11 (-53012529067663) false = box27029_12_gram51_left := by decide +kernel

private def box27029_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram51_run0 0 0 3 11 (-53012529067663) true).map Grid.toRows)
private def box27029_12_gram51_right : Option (Grid 12) := box27029_12_gram51_rightRows.map Grid.ofRows
private theorem box27029_12_gram51_right_eq : splitChild? row27029Orientation.signs box27029_12_gram51_run0 0 0 3 11 (-53012529067663) true = box27029_12_gram51_right := by decide +kernel

private def box27029_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram51_left.bind (run row27029Orientation.signs 22 0x5094549090b660b49054b9a395a3ba53904364b064a9a4b8a3b8a875a3b493b485b354b353b150b1b431b031))).map Grid.toRows)
private def box27029_12_gram52_run0 : Option (Grid 12) := box27029_12_gram52_run0Rows.map Grid.ofRows
private theorem box27029_12_gram52_run0_eq : (box27029_12_gram51_left.bind (run row27029Orientation.signs 22 0x5094549090b660b49054b9a395a3ba53904364b064a9a4b8a3b8a875a3b493b485b354b353b150b1b431b031)) = box27029_12_gram52_run0 := by decide +kernel

private theorem box27029_12_gram52_run : box27029_12_gram51_left.bind (run row27029Orientation.signs 22 0x5094549090b660b49054b9a395a3ba53904364b064a9a4b8a3b8a875a3b493b485b354b353b150b1b431b031) = box27029_12_gram52_run0 :=
  box27029_12_gram52_run0_eq

def box27029_12_gram52 : Tree 12 := .close 22 0x5094549090b660b49054b9a395a3ba53904364b064a9a4b8a3b8a875a3b493b485b354b353b150b1b431b031
private theorem box27029_12_gram52_checked : box27029_12_gram52.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram51_left = true :=
  Tree.checkToFrom_close_eq box27029_12_gram52_run (by decide +kernel)

private def box27029_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram51_right.bind (run row27029Orientation.signs 31 0x3240321042a992b6329593549254b9a395a3ba53a25332b1b2814281423121b0b2103210a3b8a875a3b493b485b384b354b381b3b25353b1b431b0312180))).map Grid.toRows)
private def box27029_12_gram53_run0 : Option (Grid 12) := box27029_12_gram53_run0Rows.map Grid.ofRows
private theorem box27029_12_gram53_run0_eq : (box27029_12_gram51_right.bind (run row27029Orientation.signs 31 0x3240321042a992b6329593549254b9a395a3ba53a25332b1b2814281423121b0b2103210a3b8a875a3b493b485b384b354b381b3b25353b1b431b0312180)) = box27029_12_gram53_run0 := by decide +kernel

private theorem box27029_12_gram53_run : box27029_12_gram51_right.bind (run row27029Orientation.signs 31 0x3240321042a992b6329593549254b9a395a3ba53a25332b1b2814281423121b0b2103210a3b8a875a3b493b485b384b354b381b3b25353b1b431b0312180) = box27029_12_gram53_run0 :=
  box27029_12_gram53_run0_eq

def box27029_12_gram53 : Tree 12 := .close 31 0x3240321042a992b6329593549254b9a395a3ba53a25332b1b2814281423121b0b2103210a3b8a875a3b493b485b384b354b381b3b25353b1b431b0312180
private theorem box27029_12_gram53_checked : box27029_12_gram53.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram51_right = true :=
  Tree.checkToFrom_close_eq box27029_12_gram53_run (by decide +kernel)

def box27029_12_gram51 : Tree 12 := .split 25 0x95baa4b8a3b8ba75b7818271a3b571b5ba7585b1b78181b385438143804321b084b34283b253605284b154b153b1b431b031 3 11 (-53012529067663) box27029_12_gram52 box27029_12_gram53
private theorem box27029_12_gram51_checked : box27029_12_gram51.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram50_left = true :=
  Tree.checkToFrom_split_eq box27029_12_gram51_run box27029_12_gram51_left_eq box27029_12_gram51_right_eq box27029_12_gram52_checked box27029_12_gram53_checked

private def box27029_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram50_right.bind (run row27029Orientation.signs 12 0x814384b34283605284b1b431b41061b5b05350b1b781b031))).map Grid.toRows)
private def box27029_12_gram54_run0 : Option (Grid 12) := box27029_12_gram54_run0Rows.map Grid.ofRows
private theorem box27029_12_gram54_run0_eq : (box27029_12_gram50_right.bind (run row27029Orientation.signs 12 0x814384b34283605284b1b431b41061b5b05350b1b781b031)) = box27029_12_gram54_run0 := by decide +kernel

private theorem box27029_12_gram54_run : box27029_12_gram50_right.bind (run row27029Orientation.signs 12 0x814384b34283605284b1b431b41061b5b05350b1b781b031) = box27029_12_gram54_run0 :=
  box27029_12_gram54_run0_eq

private def box27029_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram54_run0 0 0 3 11 (-53012529067663) false).map Grid.toRows)
private def box27029_12_gram54_left : Option (Grid 12) := box27029_12_gram54_leftRows.map Grid.ofRows
private theorem box27029_12_gram54_left_eq : splitChild? row27029Orientation.signs box27029_12_gram54_run0 0 0 3 11 (-53012529067663) false = box27029_12_gram54_left := by decide +kernel

private def box27029_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram54_run0 0 0 3 11 (-53012529067663) true).map Grid.toRows)
private def box27029_12_gram54_right : Option (Grid 12) := box27029_12_gram54_rightRows.map Grid.ofRows
private theorem box27029_12_gram54_right_eq : splitChild? row27029Orientation.signs box27029_12_gram54_run0 0 0 3 11 (-53012529067663) true = box27029_12_gram54_right := by decide +kernel

private def box27029_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram54_left.bind (run row27029Orientation.signs 32 0xb0a880a7b096ba7560b490a4a094a8b3a4b3b9a3b4a3b783b753a04380439352704174baa3b890b671b573a5ba75a3b460b4b9a495a490a49354a4b395a3b4a3b783b7539253a053a07270b190519341704174ba64a9a3b873b871b573a5ba75a875a3b495a491a4a8b3a6b385b3a4b3b783ba53b753a25385b174a573a5a3b463b481438541325064a9a4b8a3b873b8a3b584b354b354b153b150b1b431b031))).map Grid.toRows)
private def box27029_12_gram55_run0 : Option (Grid 12) := box27029_12_gram55_run0Rows.map Grid.ofRows
private theorem box27029_12_gram55_run0_eq : (box27029_12_gram54_left.bind (run row27029Orientation.signs 32 0xb0a880a7b096ba7560b490a4a094a8b3a4b3b9a3b4a3b783b753a04380439352704174baa3b890b671b573a5ba75a3b460b4b9a495a490a49354a4b395a3b4a3b783b7539253a053a07270b190519341704174ba64a9a3b873b871b573a5ba75a875a3b495a491a4a8b3a6b385b3a4b3b783ba53b753a25385b174a573a5a3b463b481438541325064a9a4b8a3b873b8a3b584b354b354b153b150b1b431b031)) = box27029_12_gram55_run0 := by decide +kernel

private def box27029_12_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram55_run0.bind (run row27029Orientation.signs 32 0xb0a880a7b096ba7560b490a4a094a8b3a4b3b9a3b4a3b783b753a04380439352704174baa3b890b671b573a5ba75a3b460b4b9a495a490a49354a4b395a3b4a3b783b7539253a053a07270b190519341704174ba64a9a3b873b871b573a5ba75))).map Grid.toRows)
private def box27029_12_gram55_run32 : Option (Grid 12) := box27029_12_gram55_run32Rows.map Grid.ofRows
private theorem box27029_12_gram55_run32_eq : (box27029_12_gram55_run0.bind (run row27029Orientation.signs 32 0xb0a880a7b096ba7560b490a4a094a8b3a4b3b9a3b4a3b783b753a04380439352704174baa3b890b671b573a5ba75a3b460b4b9a495a490a49354a4b395a3b4a3b783b7539253a053a07270b190519341704174ba64a9a3b873b871b573a5ba75)) = box27029_12_gram55_run32 := by decide +kernel

private def box27029_12_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram55_run32.bind (run row27029Orientation.signs 16 0xb0a880a7b096ba7560b490a4a094a8b3a4b3b9a3b4a3b783b753a04380439352))).map Grid.toRows)
private def box27029_12_gram55_run64 : Option (Grid 12) := box27029_12_gram55_run64Rows.map Grid.ofRows
private theorem box27029_12_gram55_run64_eq : (box27029_12_gram55_run32.bind (run row27029Orientation.signs 16 0xb0a880a7b096ba7560b490a4a094a8b3a4b3b9a3b4a3b783b753a04380439352)) = box27029_12_gram55_run64 := by decide +kernel

private theorem box27029_12_gram55_run : box27029_12_gram54_left.bind (run row27029Orientation.signs 80 0xb0a880a7b096ba7560b490a4a094a8b3a4b3b9a3b4a3b783b753a04380439352704174baa3b890b671b573a5ba75a3b460b4b9a495a490a49354a4b395a3b4a3b783b7539253a053a07270b190519341704174ba64a9a3b873b871b573a5ba75a875a3b495a491a4a8b3a6b385b3a4b3b783ba53b753a25385b174a573a5a3b463b481438541325064a9a4b8a3b873b8a3b584b354b354b153b150b1b431b031) = box27029_12_gram55_run64 :=
  run_from_eq row27029Orientation.signs 32 48 0xb0a880a7b096ba7560b490a4a094a8b3a4b3b9a3b4a3b783b753a04380439352704174baa3b890b671b573a5ba75a3b460b4b9a495a490a49354a4b395a3b4a3b783b7539253a053a07270b190519341704174ba64a9a3b873b871b573a5ba75a875a3b495a491a4a8b3a6b385b3a4b3b783ba53b753a25385b174a573a5a3b463b481438541325064a9a4b8a3b873b8a3b584b354b354b153b150b1b431b031 box27029_12_gram55_run0_eq (run_from_eq row27029Orientation.signs 32 16 0xb0a880a7b096ba7560b490a4a094a8b3a4b3b9a3b4a3b783b753a04380439352704174baa3b890b671b573a5ba75a3b460b4b9a495a490a49354a4b395a3b4a3b783b7539253a053a07270b190519341704174ba64a9a3b873b871b573a5ba75 box27029_12_gram55_run32_eq (box27029_12_gram55_run64_eq))

def box27029_12_gram55 : Tree 12 := .close 80 0xb0a880a7b096ba7560b490a4a094a8b3a4b3b9a3b4a3b783b753a04380439352704174baa3b890b671b573a5ba75a3b460b4b9a495a490a49354a4b395a3b4a3b783b7539253a053a07270b190519341704174ba64a9a3b873b871b573a5ba75a875a3b495a491a4a8b3a6b385b3a4b3b783ba53b753a25385b174a573a5a3b463b481438541325064a9a4b8a3b873b8a3b584b354b354b153b150b1b431b031
private theorem box27029_12_gram55_checked : box27029_12_gram55.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram54_left = true :=
  Tree.checkToFrom_close_eq box27029_12_gram55_run (by decide +kernel)

private def box27029_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram54_right.bind (run row27029Orientation.signs 32 0x42b6b2534231321064a9a694a6b3a4b3ba5321806350a3b8a385a875a3b463b460b485b365b3804385b165b163b18271854164b061b021b064a9a4b8a3b863b484b354b381b3b253605253b150b1b431b031))).map Grid.toRows)
private def box27029_12_gram56_run0 : Option (Grid 12) := box27029_12_gram56_run0Rows.map Grid.ofRows
private theorem box27029_12_gram56_run0_eq : (box27029_12_gram54_right.bind (run row27029Orientation.signs 32 0x42b6b2534231321064a9a694a6b3a4b3ba5321806350a3b8a385a875a3b463b460b485b365b3804385b165b163b18271854164b061b021b064a9a4b8a3b863b484b354b381b3b253605253b150b1b431b031)) = box27029_12_gram56_run0 := by decide +kernel

private def box27029_12_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram56_run0.bind (run row27029Orientation.signs 9 0x42b6b2534231321064a9a694a6b3a4b3ba53))).map Grid.toRows)
private def box27029_12_gram56_run32 : Option (Grid 12) := box27029_12_gram56_run32Rows.map Grid.ofRows
private theorem box27029_12_gram56_run32_eq : (box27029_12_gram56_run0.bind (run row27029Orientation.signs 9 0x42b6b2534231321064a9a694a6b3a4b3ba53)) = box27029_12_gram56_run32 := by decide +kernel

private theorem box27029_12_gram56_run : box27029_12_gram54_right.bind (run row27029Orientation.signs 41 0x42b6b2534231321064a9a694a6b3a4b3ba5321806350a3b8a385a875a3b463b460b485b365b3804385b165b163b18271854164b061b021b064a9a4b8a3b863b484b354b381b3b253605253b150b1b431b031) = box27029_12_gram56_run32 :=
  run_from_eq row27029Orientation.signs 32 9 0x42b6b2534231321064a9a694a6b3a4b3ba5321806350a3b8a385a875a3b463b460b485b365b3804385b165b163b18271854164b061b021b064a9a4b8a3b863b484b354b381b3b253605253b150b1b431b031 box27029_12_gram56_run0_eq (box27029_12_gram56_run32_eq)

def box27029_12_gram56 : Tree 12 := .close 41 0x42b6b2534231321064a9a694a6b3a4b3ba5321806350a3b8a385a875a3b463b460b485b365b3804385b165b163b18271854164b061b021b064a9a4b8a3b863b484b354b381b3b253605253b150b1b431b031
private theorem box27029_12_gram56_checked : box27029_12_gram56.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram54_right = true :=
  Tree.checkToFrom_close_eq box27029_12_gram56_run (by decide +kernel)

def box27029_12_gram54 : Tree 12 := .split 12 0x814384b34283605284b1b431b41061b5b05350b1b781b031 3 11 (-53012529067663) box27029_12_gram55 box27029_12_gram56
private theorem box27029_12_gram54_checked : box27029_12_gram54.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram50_right = true :=
  Tree.checkToFrom_split_eq box27029_12_gram54_run box27029_12_gram54_left_eq box27029_12_gram54_right_eq box27029_12_gram55_checked box27029_12_gram56_checked

def box27029_12_gram50 : Tree 12 := .split 4 0xb451543182b353b1 1 11 (114843107982684) box27029_12_gram51 box27029_12_gram54
private theorem box27029_12_gram50_checked : box27029_12_gram50.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram49_left = true :=
  Tree.checkToFrom_split_eq box27029_12_gram50_run box27029_12_gram50_left_eq box27029_12_gram50_right_eq box27029_12_gram51_checked box27029_12_gram54_checked

private def box27029_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram49_right.bind (run row27029Orientation.signs 2 0x428382b3))).map Grid.toRows)
private def box27029_12_gram57_run0 : Option (Grid 12) := box27029_12_gram57_run0Rows.map Grid.ofRows
private theorem box27029_12_gram57_run0_eq : (box27029_12_gram49_right.bind (run row27029Orientation.signs 2 0x428382b3)) = box27029_12_gram57_run0 := by decide +kernel

private theorem box27029_12_gram57_run : box27029_12_gram49_right.bind (run row27029Orientation.signs 2 0x428382b3) = box27029_12_gram57_run0 :=
  box27029_12_gram57_run0_eq

private def box27029_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram57_run0 0 0 1 11 (114843107982684) false).map Grid.toRows)
private def box27029_12_gram57_left : Option (Grid 12) := box27029_12_gram57_leftRows.map Grid.ofRows
private theorem box27029_12_gram57_left_eq : splitChild? row27029Orientation.signs box27029_12_gram57_run0 0 0 1 11 (114843107982684) false = box27029_12_gram57_left := by decide +kernel

private def box27029_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram57_run0 0 0 1 11 (114843107982684) true).map Grid.toRows)
private def box27029_12_gram57_right : Option (Grid 12) := box27029_12_gram57_rightRows.map Grid.ofRows
private theorem box27029_12_gram57_right_eq : splitChild? row27029Orientation.signs box27029_12_gram57_run0 0 0 1 11 (114843107982684) true = box27029_12_gram57_right := by decide +kernel

private def box27029_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram57_left.bind (run row27029Orientation.signs 32 0xba93a382a3727352b932a251324021404230321042b932b992b6b29693b4a39492b382b3b963b9436352423121b03210b26593b465b3b963635221b0b26593b465b3b953b943635293b465b363203210b95321b0328093b4b953b253b9438043652161b021b03280b21093b463b484b380b3605253b150b1b431b031))).map Grid.toRows)
private def box27029_12_gram58_run0 : Option (Grid 12) := box27029_12_gram58_run0Rows.map Grid.ofRows
private theorem box27029_12_gram58_run0_eq : (box27029_12_gram57_left.bind (run row27029Orientation.signs 32 0xba93a382a3727352b932a251324021404230321042b932b992b6b29693b4a39492b382b3b963b9436352423121b03210b26593b465b3b963635221b0b26593b465b3b953b943635293b465b363203210b95321b0328093b4b953b253b9438043652161b021b03280b21093b463b484b380b3605253b150b1b431b031)) = box27029_12_gram58_run0 := by decide +kernel

private def box27029_12_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram58_run0.bind (run row27029Orientation.signs 30 0xba93a382a3727352b932a251324021404230321042b932b992b6b29693b4a39492b382b3b963b9436352423121b03210b26593b465b3b963635221b0))).map Grid.toRows)
private def box27029_12_gram58_run32 : Option (Grid 12) := box27029_12_gram58_run32Rows.map Grid.ofRows
private theorem box27029_12_gram58_run32_eq : (box27029_12_gram58_run0.bind (run row27029Orientation.signs 30 0xba93a382a3727352b932a251324021404230321042b932b992b6b29693b4a39492b382b3b963b9436352423121b03210b26593b465b3b963635221b0)) = box27029_12_gram58_run32 := by decide +kernel

private theorem box27029_12_gram58_run : box27029_12_gram57_left.bind (run row27029Orientation.signs 62 0xba93a382a3727352b932a251324021404230321042b932b992b6b29693b4a39492b382b3b963b9436352423121b03210b26593b465b3b963635221b0b26593b465b3b953b943635293b465b363203210b95321b0328093b4b953b253b9438043652161b021b03280b21093b463b484b380b3605253b150b1b431b031) = box27029_12_gram58_run32 :=
  run_from_eq row27029Orientation.signs 32 30 0xba93a382a3727352b932a251324021404230321042b932b992b6b29693b4a39492b382b3b963b9436352423121b03210b26593b465b3b963635221b0b26593b465b3b953b943635293b465b363203210b95321b0328093b4b953b253b9438043652161b021b03280b21093b463b484b380b3605253b150b1b431b031 box27029_12_gram58_run0_eq (box27029_12_gram58_run32_eq)

def box27029_12_gram58 : Tree 12 := .close 62 0xba93a382a3727352b932a251324021404230321042b932b992b6b29693b4a39492b382b3b963b9436352423121b03210b26593b465b3b963635221b0b26593b465b3b953b943635293b465b363203210b95321b0328093b4b953b253b9438043652161b021b03280b21093b463b484b380b3605253b150b1b431b031
private theorem box27029_12_gram58_checked : box27029_12_gram58.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram57_left = true :=
  Tree.checkToFrom_close_eq box27029_12_gram58_run (by decide +kernel)

private def box27029_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram57_right.bind (run row27029Orientation.signs 20 0x63203210328063b8804365b1867161b021b0b21071b561b593b484b3b253605250b1b781b431b031))).map Grid.toRows)
private def box27029_12_gram59_run0 : Option (Grid 12) := box27029_12_gram59_run0Rows.map Grid.ofRows
private theorem box27029_12_gram59_run0_eq : (box27029_12_gram57_right.bind (run row27029Orientation.signs 20 0x63203210328063b8804365b1867161b021b0b21071b561b593b484b3b253605250b1b781b431b031)) = box27029_12_gram59_run0 := by decide +kernel

private theorem box27029_12_gram59_run : box27029_12_gram57_right.bind (run row27029Orientation.signs 20 0x63203210328063b8804365b1867161b021b0b21071b561b593b484b3b253605250b1b781b431b031) = box27029_12_gram59_run0 :=
  box27029_12_gram59_run0_eq

private def box27029_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram59_run0 0 0 3 11 (-35396284012193) false).map Grid.toRows)
private def box27029_12_gram59_left : Option (Grid 12) := box27029_12_gram59_leftRows.map Grid.ofRows
private theorem box27029_12_gram59_left_eq : splitChild? row27029Orientation.signs box27029_12_gram59_run0 0 0 3 11 (-35396284012193) false = box27029_12_gram59_left := by decide +kernel

private def box27029_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram59_run0 0 0 3 11 (-35396284012193) true).map Grid.toRows)
private def box27029_12_gram59_right : Option (Grid 12) := box27029_12_gram59_rightRows.map Grid.ofRows
private theorem box27029_12_gram59_right_eq : splitChild? row27029Orientation.signs box27029_12_gram59_run0 0 0 3 11 (-35396284012193) true = box27029_12_gram59_right := by decide +kernel

private def box27029_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram59_left.bind (run row27029Orientation.signs 32 0x5094956465b364b354b395a3b46390626352321064a9a3b892b6a3b493b463b460b49254a6b395b365b3b9a3b963b2539253a38263528271423121806320321064a9a4b8a385ba75a87593b485b365b3b953a25385b163b1b7818271852161b04280328021803210a3b493b463b481b3b9538143804360b164b061b021b064a9a4b8a3b8a3b593b484b354b382b3b953b25353b150b1b431b031))).map Grid.toRows)
private def box27029_12_gram60_run0 : Option (Grid 12) := box27029_12_gram60_run0Rows.map Grid.ofRows
private theorem box27029_12_gram60_run0_eq : (box27029_12_gram59_left.bind (run row27029Orientation.signs 32 0x5094956465b364b354b395a3b46390626352321064a9a3b892b6a3b493b463b460b49254a6b395b365b3b9a3b963b2539253a38263528271423121806320321064a9a4b8a385ba75a87593b485b365b3b953a25385b163b1b7818271852161b04280328021803210a3b493b463b481b3b9538143804360b164b061b021b064a9a4b8a3b8a3b593b484b354b382b3b953b25353b150b1b431b031)) = box27029_12_gram60_run0 := by decide +kernel

private def box27029_12_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram60_run0.bind (run row27029Orientation.signs 32 0x5094956465b364b354b395a3b46390626352321064a9a3b892b6a3b493b463b460b49254a6b395b365b3b9a3b963b2539253a38263528271423121806320321064a9a4b8a385ba75a87593b485b365b3b953a25385b163b1b781))).map Grid.toRows)
private def box27029_12_gram60_run32 : Option (Grid 12) := box27029_12_gram60_run32Rows.map Grid.ofRows
private theorem box27029_12_gram60_run32_eq : (box27029_12_gram60_run0.bind (run row27029Orientation.signs 32 0x5094956465b364b354b395a3b46390626352321064a9a3b892b6a3b493b463b460b49254a6b395b365b3b9a3b963b2539253a38263528271423121806320321064a9a4b8a385ba75a87593b485b365b3b953a25385b163b1b781)) = box27029_12_gram60_run32 := by decide +kernel

private def box27029_12_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram60_run32.bind (run row27029Orientation.signs 13 0x5094956465b364b354b395a3b46390626352321064a9a3b892b6))).map Grid.toRows)
private def box27029_12_gram60_run64 : Option (Grid 12) := box27029_12_gram60_run64Rows.map Grid.ofRows
private theorem box27029_12_gram60_run64_eq : (box27029_12_gram60_run32.bind (run row27029Orientation.signs 13 0x5094956465b364b354b395a3b46390626352321064a9a3b892b6)) = box27029_12_gram60_run64 := by decide +kernel

private theorem box27029_12_gram60_run : box27029_12_gram59_left.bind (run row27029Orientation.signs 77 0x5094956465b364b354b395a3b46390626352321064a9a3b892b6a3b493b463b460b49254a6b395b365b3b9a3b963b2539253a38263528271423121806320321064a9a4b8a385ba75a87593b485b365b3b953a25385b163b1b7818271852161b04280328021803210a3b493b463b481b3b9538143804360b164b061b021b064a9a4b8a3b8a3b593b484b354b382b3b953b25353b150b1b431b031) = box27029_12_gram60_run64 :=
  run_from_eq row27029Orientation.signs 32 45 0x5094956465b364b354b395a3b46390626352321064a9a3b892b6a3b493b463b460b49254a6b395b365b3b9a3b963b2539253a38263528271423121806320321064a9a4b8a385ba75a87593b485b365b3b953a25385b163b1b7818271852161b04280328021803210a3b493b463b481b3b9538143804360b164b061b021b064a9a4b8a3b8a3b593b484b354b382b3b953b25353b150b1b431b031 box27029_12_gram60_run0_eq (run_from_eq row27029Orientation.signs 32 13 0x5094956465b364b354b395a3b46390626352321064a9a3b892b6a3b493b463b460b49254a6b395b365b3b9a3b963b2539253a38263528271423121806320321064a9a4b8a385ba75a87593b485b365b3b953a25385b163b1b781 box27029_12_gram60_run32_eq (box27029_12_gram60_run64_eq))

def box27029_12_gram60 : Tree 12 := .close 77 0x5094956465b364b354b395a3b46390626352321064a9a3b892b6a3b493b463b460b49254a6b395b365b3b9a3b963b2539253a38263528271423121806320321064a9a4b8a385ba75a87593b485b365b3b953a25385b163b1b7818271852161b04280328021803210a3b493b463b481b3b9538143804360b164b061b021b064a9a4b8a3b8a3b593b484b354b382b3b953b25353b150b1b431b031
private theorem box27029_12_gram60_checked : box27029_12_gram60.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram59_left = true :=
  Tree.checkToFrom_close_eq box27029_12_gram60_run (by decide +kernel)

private def box27029_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram59_right.bind (run row27029Orientation.signs 32 0xb29692b4b29492b3b9a3b283b963a3826352428042303210a3b832b8a287a3b5ba7593b465b382b3b95382714231b72121b0328063506320b21032b893b463b465b384b381b380b3b283b953b25353b160b1b431b031))).map Grid.toRows)
private def box27029_12_gram61_run0 : Option (Grid 12) := box27029_12_gram61_run0Rows.map Grid.ofRows
private theorem box27029_12_gram61_run0_eq : (box27029_12_gram59_right.bind (run row27029Orientation.signs 32 0xb29692b4b29492b3b9a3b283b963a3826352428042303210a3b832b8a287a3b5ba7593b465b382b3b95382714231b72121b0328063506320b21032b893b463b465b384b381b380b3b283b953b25353b160b1b431b031)) = box27029_12_gram61_run0 := by decide +kernel

private def box27029_12_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram61_run0.bind (run row27029Orientation.signs 11 0xb29692b4b29492b3b9a3b283b963a382635242804230))).map Grid.toRows)
private def box27029_12_gram61_run32 : Option (Grid 12) := box27029_12_gram61_run32Rows.map Grid.ofRows
private theorem box27029_12_gram61_run32_eq : (box27029_12_gram61_run0.bind (run row27029Orientation.signs 11 0xb29692b4b29492b3b9a3b283b963a382635242804230)) = box27029_12_gram61_run32 := by decide +kernel

private theorem box27029_12_gram61_run : box27029_12_gram59_right.bind (run row27029Orientation.signs 43 0xb29692b4b29492b3b9a3b283b963a3826352428042303210a3b832b8a287a3b5ba7593b465b382b3b95382714231b72121b0328063506320b21032b893b463b465b384b381b380b3b283b953b25353b160b1b431b031) = box27029_12_gram61_run32 :=
  run_from_eq row27029Orientation.signs 32 11 0xb29692b4b29492b3b9a3b283b963a3826352428042303210a3b832b8a287a3b5ba7593b465b382b3b95382714231b72121b0328063506320b21032b893b463b465b384b381b380b3b283b953b25353b160b1b431b031 box27029_12_gram61_run0_eq (box27029_12_gram61_run32_eq)

def box27029_12_gram61 : Tree 12 := .close 43 0xb29692b4b29492b3b9a3b283b963a3826352428042303210a3b832b8a287a3b5ba7593b465b382b3b95382714231b72121b0328063506320b21032b893b463b465b384b381b380b3b283b953b25353b160b1b431b031
private theorem box27029_12_gram61_checked : box27029_12_gram61.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram59_right = true :=
  Tree.checkToFrom_close_eq box27029_12_gram61_run (by decide +kernel)

def box27029_12_gram59 : Tree 12 := .split 20 0x63203210328063b8804365b1867161b021b0b21071b561b593b484b3b253605250b1b781b431b031 3 11 (-35396284012193) box27029_12_gram60 box27029_12_gram61
private theorem box27029_12_gram59_checked : box27029_12_gram59.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram57_right = true :=
  Tree.checkToFrom_split_eq box27029_12_gram59_run box27029_12_gram59_left_eq box27029_12_gram59_right_eq box27029_12_gram60_checked box27029_12_gram61_checked

def box27029_12_gram57 : Tree 12 := .split 2 0x428382b3 1 11 (114843107982684) box27029_12_gram58 box27029_12_gram59
private theorem box27029_12_gram57_checked : box27029_12_gram57.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram49_right = true :=
  Tree.checkToFrom_split_eq box27029_12_gram57_run box27029_12_gram57_left_eq box27029_12_gram57_right_eq box27029_12_gram58_checked box27029_12_gram59_checked

def box27029_12_gram49 : Tree 12 := .split 2 0xb451b051 3 11 (-44204406539928) box27029_12_gram50 box27029_12_gram57
private theorem box27029_12_gram49_checked : box27029_12_gram49.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram43_right = true :=
  Tree.checkToFrom_split_eq box27029_12_gram49_run box27029_12_gram49_left_eq box27029_12_gram49_right_eq box27029_12_gram50_checked box27029_12_gram57_checked

def box27029_12_gram43 : Tree 12 := .split 0 0x0 1 11 (104426725544245) box27029_12_gram44 box27029_12_gram49
theorem box27029_12_gram43_checked : box27029_12_gram43.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram19_right = true :=
  Tree.checkToFrom_split_eq box27029_12_gram43_run box27029_12_gram43_left_eq box27029_12_gram43_right_eq box27029_12_gram44_checked box27029_12_gram49_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
