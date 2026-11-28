module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box13.Bounds

/-! # Gram checks for row 27970 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_13_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram84_right.bind (run row27970Orientation.signs 1 0x43b8))).map Grid.toRows)
private def box27970_13_gram102_run0 : Option (Grid 12) := box27970_13_gram102_run0Rows.map Grid.ofRows
private theorem box27970_13_gram102_run0_eq : (box27970_13_gram84_right.bind (run row27970Orientation.signs 1 0x43b8)) = box27970_13_gram102_run0 := by decide +kernel

private theorem box27970_13_gram102_run : box27970_13_gram84_right.bind (run row27970Orientation.signs 1 0x43b8) = box27970_13_gram102_run0 :=
  box27970_13_gram102_run0_eq

private def box27970_13_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram102_run0 0 0 1 11 (92276533657368) false).map Grid.toRows)
private def box27970_13_gram102_left : Option (Grid 12) := box27970_13_gram102_leftRows.map Grid.ofRows
private theorem box27970_13_gram102_left_eq : splitChild? row27970Orientation.signs box27970_13_gram102_run0 0 0 1 11 (92276533657368) false = box27970_13_gram102_left := by decide +kernel

private def box27970_13_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram102_run0 0 0 1 11 (92276533657368) true).map Grid.toRows)
private def box27970_13_gram102_right : Option (Grid 12) := box27970_13_gram102_rightRows.map Grid.ofRows
private theorem box27970_13_gram102_right_eq : splitChild? row27970Orientation.signs box27970_13_gram102_run0 0 0 1 11 (92276533657368) true = box27970_13_gram102_right := by decide +kernel

private def box27970_13_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram102_left.bind (run row27970Orientation.signs 6 0x75b4b04343b1b781b451b031))).map Grid.toRows)
private def box27970_13_gram103_run0 : Option (Grid 12) := box27970_13_gram103_run0Rows.map Grid.ofRows
private theorem box27970_13_gram103_run0_eq : (box27970_13_gram102_left.bind (run row27970Orientation.signs 6 0x75b4b04343b1b781b451b031)) = box27970_13_gram103_run0 := by decide +kernel

private theorem box27970_13_gram103_run : box27970_13_gram102_left.bind (run row27970Orientation.signs 6 0x75b4b04343b1b781b451b031) = box27970_13_gram103_run0 :=
  box27970_13_gram103_run0_eq

private def box27970_13_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram103_run0 0 0 3 11 (-84331571393968) false).map Grid.toRows)
private def box27970_13_gram103_left : Option (Grid 12) := box27970_13_gram103_leftRows.map Grid.ofRows
private theorem box27970_13_gram103_left_eq : splitChild? row27970Orientation.signs box27970_13_gram103_run0 0 0 3 11 (-84331571393968) false = box27970_13_gram103_left := by decide +kernel

private def box27970_13_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram103_run0 0 0 3 11 (-84331571393968) true).map Grid.toRows)
private def box27970_13_gram103_right : Option (Grid 12) := box27970_13_gram103_rightRows.map Grid.ofRows
private theorem box27970_13_gram103_right_eq : splitChild? row27970Orientation.signs box27970_13_gram103_run0 0 0 3 11 (-84331571393968) true = box27970_13_gram103_right := by decide +kernel

private def box27970_13_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram103_left.bind (run row27970Orientation.signs 11 0x321021b0b274ba9391b8a39598b395b381b353b1b031))).map Grid.toRows)
private def box27970_13_gram104_run0 : Option (Grid 12) := box27970_13_gram104_run0Rows.map Grid.ofRows
private theorem box27970_13_gram104_run0_eq : (box27970_13_gram103_left.bind (run row27970Orientation.signs 11 0x321021b0b274ba9391b8a39598b395b381b353b1b031)) = box27970_13_gram104_run0 := by decide +kernel

private theorem box27970_13_gram104_run : box27970_13_gram103_left.bind (run row27970Orientation.signs 11 0x321021b0b274ba9391b8a39598b395b381b353b1b031) = box27970_13_gram104_run0 :=
  box27970_13_gram104_run0_eq

private def box27970_13_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram104_run0 0 0 1 11 (81510826731528) false).map Grid.toRows)
private def box27970_13_gram104_left : Option (Grid 12) := box27970_13_gram104_leftRows.map Grid.ofRows
private theorem box27970_13_gram104_left_eq : splitChild? row27970Orientation.signs box27970_13_gram104_run0 0 0 1 11 (81510826731528) false = box27970_13_gram104_left := by decide +kernel

private def box27970_13_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram104_run0 0 0 1 11 (81510826731528) true).map Grid.toRows)
private def box27970_13_gram104_right : Option (Grid 12) := box27970_13_gram104_rightRows.map Grid.ofRows
private theorem box27970_13_gram104_right_eq : splitChild? row27970Orientation.signs box27970_13_gram104_run0 0 0 1 11 (81510826731528) true = box27970_13_gram104_right := by decide +kernel

private def box27970_13_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram104_left.bind (run row27970Orientation.signs 32 0xb0a6a0b4ba43a04360b2ba62a06260b1b281a281827161b021b0a8b9a3b9b2a661b38193ba53a253ba43a14352b03210a3b963b996b491b39453ba4353b143b152b150b140b1b451b03121b0))).map Grid.toRows)
private def box27970_13_gram105_run0 : Option (Grid 12) := box27970_13_gram105_run0Rows.map Grid.ofRows
private theorem box27970_13_gram105_run0_eq : (box27970_13_gram104_left.bind (run row27970Orientation.signs 32 0xb0a6a0b4ba43a04360b2ba62a06260b1b281a281827161b021b0a8b9a3b9b2a661b38193ba53a253ba43a14352b03210a3b963b996b491b39453ba4353b143b152b150b140b1b451b03121b0)) = box27970_13_gram105_run0 := by decide +kernel

private def box27970_13_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram105_run0.bind (run row27970Orientation.signs 6 0xb0a6a0b4ba43a04360b2ba62))).map Grid.toRows)
private def box27970_13_gram105_run32 : Option (Grid 12) := box27970_13_gram105_run32Rows.map Grid.ofRows
private theorem box27970_13_gram105_run32_eq : (box27970_13_gram105_run0.bind (run row27970Orientation.signs 6 0xb0a6a0b4ba43a04360b2ba62)) = box27970_13_gram105_run32 := by decide +kernel

private theorem box27970_13_gram105_run : box27970_13_gram104_left.bind (run row27970Orientation.signs 38 0xb0a6a0b4ba43a04360b2ba62a06260b1b281a281827161b021b0a8b9a3b9b2a661b38193ba53a253ba43a14352b03210a3b963b996b491b39453ba4353b143b152b150b140b1b451b03121b0) = box27970_13_gram105_run32 :=
  run_from_eq row27970Orientation.signs 32 6 0xb0a6a0b4ba43a04360b2ba62a06260b1b281a281827161b021b0a8b9a3b9b2a661b38193ba53a253ba43a14352b03210a3b963b996b491b39453ba4353b143b152b150b140b1b451b03121b0 box27970_13_gram105_run0_eq (box27970_13_gram105_run32_eq)

def box27970_13_gram105 : Tree 12 := .close 38 0xb0a6a0b4ba43a04360b2ba62a06260b1b281a281827161b021b0a8b9a3b9b2a661b38193ba53a253ba43a14352b03210a3b963b996b491b39453ba4353b143b152b150b140b1b451b03121b0
private theorem box27970_13_gram105_checked : box27970_13_gram105.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram104_left = true :=
  Tree.checkToFrom_close_eq box27970_13_gram105_run (by decide +kernel)

private def box27970_13_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram104_right.bind (run row27970Orientation.signs 32 0xa5323271534143a02130a3b973b832b85297a2b6b2a692a532a5ba93a253a053a062a35252b1b2818271b721972121b0ba403210a3b997b85297b2a692a571b452749283ba53a253a053a06282b152b142b1b721972121b0ba40a3b997b8b2a692a55274a253a06252b142b1a2818271b72121b0ba403210a8b9b2a671b460b4a1845274ba53a253a053a06252b142b160b1b781a281827142b021b03210a8b9a3b964a8b2a692a671b461b4a18464b361b3ba53a253ba43a143534152b021b0a8b963b9a39596b4b27495b394b391b381b3ba4384b153b143b152b142b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_13_gram106_run0 : Option (Grid 12) := box27970_13_gram106_run0Rows.map Grid.ofRows
private theorem box27970_13_gram106_run0_eq : (box27970_13_gram104_right.bind (run row27970Orientation.signs 32 0xa5323271534143a02130a3b973b832b85297a2b6b2a692a532a5ba93a253a053a062a35252b1b2818271b721972121b0ba403210a3b997b85297b2a692a571b452749283ba53a253a053a06282b152b142b1b721972121b0ba40a3b997b8b2a692a55274a253a06252b142b1a2818271b72121b0ba403210a8b9b2a671b460b4a1845274ba53a253a053a06252b142b160b1b781a281827142b021b03210a8b9a3b964a8b2a692a671b461b4a18464b361b3ba53a253ba43a143534152b021b0a8b963b9a39596b4b27495b394b391b381b3ba4384b153b143b152b142b150b140b1b781b451b031)) = box27970_13_gram106_run0 := by decide +kernel

private def box27970_13_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram106_run0.bind (run row27970Orientation.signs 32 0xa5323271534143a02130a3b973b832b85297a2b6b2a692a532a5ba93a253a053a062a35252b1b2818271b721972121b0ba403210a3b997b85297b2a692a571b452749283ba53a253a053a06282b152b142b1b721972121b0ba40a3b997b8b2a692a55274a253a06252b142b1a2818271b72121b0ba403210a8b9b2a671b460b4a1845274ba53a253a053a06252b142b160b1b781a281827142b021b03210a8b9a3b964a8b2a692a6))).map Grid.toRows)
private def box27970_13_gram106_run32 : Option (Grid 12) := box27970_13_gram106_run32Rows.map Grid.ofRows
private theorem box27970_13_gram106_run32_eq : (box27970_13_gram106_run0.bind (run row27970Orientation.signs 32 0xa5323271534143a02130a3b973b832b85297a2b6b2a692a532a5ba93a253a053a062a35252b1b2818271b721972121b0ba403210a3b997b85297b2a692a571b452749283ba53a253a053a06282b152b142b1b721972121b0ba40a3b997b8b2a692a55274a253a06252b142b1a2818271b72121b0ba403210a8b9b2a671b460b4a1845274ba53a253a053a06252b142b160b1b781a281827142b021b03210a8b9a3b964a8b2a692a6)) = box27970_13_gram106_run32 := by decide +kernel

private def box27970_13_gram106_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram106_run32.bind (run row27970Orientation.signs 32 0xa5323271534143a02130a3b973b832b85297a2b6b2a692a532a5ba93a253a053a062a35252b1b2818271b721972121b0ba403210a3b997b85297b2a692a571b452749283ba53a253a053a06282b152b142b1b721972121b0ba40a3b997b8b2a692a55274a253a062))).map Grid.toRows)
private def box27970_13_gram106_run64 : Option (Grid 12) := box27970_13_gram106_run64Rows.map Grid.ofRows
private theorem box27970_13_gram106_run64_eq : (box27970_13_gram106_run32.bind (run row27970Orientation.signs 32 0xa5323271534143a02130a3b973b832b85297a2b6b2a692a532a5ba93a253a053a062a35252b1b2818271b721972121b0ba403210a3b997b85297b2a692a571b452749283ba53a253a053a06282b152b142b1b721972121b0ba40a3b997b8b2a692a55274a253a062)) = box27970_13_gram106_run64 := by decide +kernel

private def box27970_13_gram106_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram106_run64.bind (run row27970Orientation.signs 20 0xa5323271534143a02130a3b973b832b85297a2b6b2a692a532a5ba93a253a053a062a35252b1b281))).map Grid.toRows)
private def box27970_13_gram106_run96 : Option (Grid 12) := box27970_13_gram106_run96Rows.map Grid.ofRows
private theorem box27970_13_gram106_run96_eq : (box27970_13_gram106_run64.bind (run row27970Orientation.signs 20 0xa5323271534143a02130a3b973b832b85297a2b6b2a692a532a5ba93a253a053a062a35252b1b281)) = box27970_13_gram106_run96 := by decide +kernel

private theorem box27970_13_gram106_run : box27970_13_gram104_right.bind (run row27970Orientation.signs 116 0xa5323271534143a02130a3b973b832b85297a2b6b2a692a532a5ba93a253a053a062a35252b1b2818271b721972121b0ba403210a3b997b85297b2a692a571b452749283ba53a253a053a06282b152b142b1b721972121b0ba40a3b997b8b2a692a55274a253a06252b142b1a2818271b72121b0ba403210a8b9b2a671b460b4a1845274ba53a253a053a06252b142b160b1b781a281827142b021b03210a8b9a3b964a8b2a692a671b461b4a18464b361b3ba53a253ba43a143534152b021b0a8b963b9a39596b4b27495b394b391b381b3ba4384b153b143b152b142b150b140b1b781b451b031) = box27970_13_gram106_run96 :=
  run_from_eq row27970Orientation.signs 32 84 0xa5323271534143a02130a3b973b832b85297a2b6b2a692a532a5ba93a253a053a062a35252b1b2818271b721972121b0ba403210a3b997b85297b2a692a571b452749283ba53a253a053a06282b152b142b1b721972121b0ba40a3b997b8b2a692a55274a253a06252b142b1a2818271b72121b0ba403210a8b9b2a671b460b4a1845274ba53a253a053a06252b142b160b1b781a281827142b021b03210a8b9a3b964a8b2a692a671b461b4a18464b361b3ba53a253ba43a143534152b021b0a8b963b9a39596b4b27495b394b391b381b3ba4384b153b143b152b142b150b140b1b781b451b031 box27970_13_gram106_run0_eq (run_from_eq row27970Orientation.signs 32 52 0xa5323271534143a02130a3b973b832b85297a2b6b2a692a532a5ba93a253a053a062a35252b1b2818271b721972121b0ba403210a3b997b85297b2a692a571b452749283ba53a253a053a06282b152b142b1b721972121b0ba40a3b997b8b2a692a55274a253a06252b142b1a2818271b72121b0ba403210a8b9b2a671b460b4a1845274ba53a253a053a06252b142b160b1b781a281827142b021b03210a8b9a3b964a8b2a692a6 box27970_13_gram106_run32_eq (run_from_eq row27970Orientation.signs 32 20 0xa5323271534143a02130a3b973b832b85297a2b6b2a692a532a5ba93a253a053a062a35252b1b2818271b721972121b0ba403210a3b997b85297b2a692a571b452749283ba53a253a053a06282b152b142b1b721972121b0ba40a3b997b8b2a692a55274a253a062 box27970_13_gram106_run64_eq (box27970_13_gram106_run96_eq)))

def box27970_13_gram106 : Tree 12 := .close 116 0xa5323271534143a02130a3b973b832b85297a2b6b2a692a532a5ba93a253a053a062a35252b1b2818271b721972121b0ba403210a3b997b85297b2a692a571b452749283ba53a253a053a06282b152b142b1b721972121b0ba40a3b997b8b2a692a55274a253a06252b142b1a2818271b72121b0ba403210a8b9b2a671b460b4a1845274ba53a253a053a06252b142b160b1b781a281827142b021b03210a8b9a3b964a8b2a692a671b461b4a18464b361b3ba53a253ba43a143534152b021b0a8b963b9a39596b4b27495b394b391b381b3ba4384b153b143b152b142b150b140b1b781b451b031
private theorem box27970_13_gram106_checked : box27970_13_gram106.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram104_right = true :=
  Tree.checkToFrom_close_eq box27970_13_gram106_run (by decide +kernel)

def box27970_13_gram104 : Tree 12 := .split 11 0x321021b0b274ba9391b8a39598b395b381b353b1b031 1 11 (81510826731528) box27970_13_gram105 box27970_13_gram106
private theorem box27970_13_gram104_checked : box27970_13_gram104.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram103_left = true :=
  Tree.checkToFrom_split_eq box27970_13_gram104_run box27970_13_gram104_left_eq box27970_13_gram104_right_eq box27970_13_gram105_checked box27970_13_gram106_checked

private def box27970_13_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram103_right.bind (run row27970Orientation.signs 32 0x527442b1b2a6a253527442b1321021b0b2a6a25352b03210b2a6a25352b021b03210b2a6a25321b03210b274527442b021b0b274ba435210a39595b3504353b143b150b140b1b031))).map Grid.toRows)
private def box27970_13_gram107_run0 : Option (Grid 12) := box27970_13_gram107_run0Rows.map Grid.ofRows
private theorem box27970_13_gram107_run0_eq : (box27970_13_gram103_right.bind (run row27970Orientation.signs 32 0x527442b1b2a6a253527442b1321021b0b2a6a25352b03210b2a6a25352b021b03210b2a6a25321b03210b274527442b021b0b274ba435210a39595b3504353b143b150b140b1b031)) = box27970_13_gram107_run0 := by decide +kernel

private def box27970_13_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram107_run0.bind (run row27970Orientation.signs 4 0x527442b1b2a6a253))).map Grid.toRows)
private def box27970_13_gram107_run32 : Option (Grid 12) := box27970_13_gram107_run32Rows.map Grid.ofRows
private theorem box27970_13_gram107_run32_eq : (box27970_13_gram107_run0.bind (run row27970Orientation.signs 4 0x527442b1b2a6a253)) = box27970_13_gram107_run32 := by decide +kernel

private theorem box27970_13_gram107_run : box27970_13_gram103_right.bind (run row27970Orientation.signs 36 0x527442b1b2a6a253527442b1321021b0b2a6a25352b03210b2a6a25352b021b03210b2a6a25321b03210b274527442b021b0b274ba435210a39595b3504353b143b150b140b1b031) = box27970_13_gram107_run32 :=
  run_from_eq row27970Orientation.signs 32 4 0x527442b1b2a6a253527442b1321021b0b2a6a25352b03210b2a6a25352b021b03210b2a6a25321b03210b274527442b021b0b274ba435210a39595b3504353b143b150b140b1b031 box27970_13_gram107_run0_eq (box27970_13_gram107_run32_eq)

private def box27970_13_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram107_run32 0 0 1 11 (81510826731528) false).map Grid.toRows)
private def box27970_13_gram107_left : Option (Grid 12) := box27970_13_gram107_leftRows.map Grid.ofRows
private theorem box27970_13_gram107_left_eq : splitChild? row27970Orientation.signs box27970_13_gram107_run32 0 0 1 11 (81510826731528) false = box27970_13_gram107_left := by decide +kernel

private def box27970_13_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram107_run32 0 0 1 11 (81510826731528) true).map Grid.toRows)
private def box27970_13_gram107_right : Option (Grid 12) := box27970_13_gram107_rightRows.map Grid.ofRows
private theorem box27970_13_gram107_right_eq : splitChild? row27970Orientation.signs box27970_13_gram107_run32 0 0 1 11 (81510826731528) true = box27970_13_gram107_right := by decide +kernel

private def box27970_13_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram107_left.bind (run row27970Orientation.signs 11 0xa2b6a253ba4352b1b210a3b9ba4353b143b1b451b031))).map Grid.toRows)
private def box27970_13_gram108_run0 : Option (Grid 12) := box27970_13_gram108_run0Rows.map Grid.ofRows
private theorem box27970_13_gram108_run0_eq : (box27970_13_gram107_left.bind (run row27970Orientation.signs 11 0xa2b6a253ba4352b1b210a3b9ba4353b143b1b451b031)) = box27970_13_gram108_run0 := by decide +kernel

private theorem box27970_13_gram108_run : box27970_13_gram107_left.bind (run row27970Orientation.signs 11 0xa2b6a253ba4352b1b210a3b9ba4353b143b1b451b031) = box27970_13_gram108_run0 :=
  box27970_13_gram108_run0_eq

def box27970_13_gram108 : Tree 12 := .close 11 0xa2b6a253ba4352b1b210a3b9ba4353b143b1b451b031
private theorem box27970_13_gram108_checked : box27970_13_gram108.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram107_left = true :=
  Tree.checkToFrom_close_eq box27970_13_gram108_run (by decide +kernel)

private def box27970_13_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram107_right.bind (run row27970Orientation.signs 22 0xa53252b13210a3b9a2b65274ba4342b1b281827121b0a3b9b2a681b3a253ba4353b143b152b1b451b03121b0))).map Grid.toRows)
private def box27970_13_gram109_run0 : Option (Grid 12) := box27970_13_gram109_run0Rows.map Grid.ofRows
private theorem box27970_13_gram109_run0_eq : (box27970_13_gram107_right.bind (run row27970Orientation.signs 22 0xa53252b13210a3b9a2b65274ba4342b1b281827121b0a3b9b2a681b3a253ba4353b143b152b1b451b03121b0)) = box27970_13_gram109_run0 := by decide +kernel

private theorem box27970_13_gram109_run : box27970_13_gram107_right.bind (run row27970Orientation.signs 22 0xa53252b13210a3b9a2b65274ba4342b1b281827121b0a3b9b2a681b3a253ba4353b143b152b1b451b03121b0) = box27970_13_gram109_run0 :=
  box27970_13_gram109_run0_eq

def box27970_13_gram109 : Tree 12 := .close 22 0xa53252b13210a3b9a2b65274ba4342b1b281827121b0a3b9b2a681b3a253ba4353b143b152b1b451b03121b0
private theorem box27970_13_gram109_checked : box27970_13_gram109.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram107_right = true :=
  Tree.checkToFrom_close_eq box27970_13_gram109_run (by decide +kernel)

def box27970_13_gram107 : Tree 12 := .split 36 0x527442b1b2a6a253527442b1321021b0b2a6a25352b03210b2a6a25352b021b03210b2a6a25321b03210b274527442b021b0b274ba435210a39595b3504353b143b150b140b1b031 1 11 (81510826731528) box27970_13_gram108 box27970_13_gram109
private theorem box27970_13_gram107_checked : box27970_13_gram107.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram103_right = true :=
  Tree.checkToFrom_split_eq box27970_13_gram107_run box27970_13_gram107_left_eq box27970_13_gram107_right_eq box27970_13_gram108_checked box27970_13_gram109_checked

def box27970_13_gram103 : Tree 12 := .split 6 0x75b4b04343b1b781b451b031 3 11 (-84331571393968) box27970_13_gram104 box27970_13_gram107
private theorem box27970_13_gram103_checked : box27970_13_gram103.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram102_left = true :=
  Tree.checkToFrom_split_eq box27970_13_gram103_run box27970_13_gram103_left_eq box27970_13_gram103_right_eq box27970_13_gram104_checked box27970_13_gram107_checked

private def box27970_13_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram102_right.bind (run row27970Orientation.signs 14 0xb78171b4b274b78171b4b78143b871b484b143b1b781b451b051b741))).map Grid.toRows)
private def box27970_13_gram110_run0 : Option (Grid 12) := box27970_13_gram110_run0Rows.map Grid.ofRows
private theorem box27970_13_gram110_run0_eq : (box27970_13_gram102_right.bind (run row27970Orientation.signs 14 0xb78171b4b274b78171b4b78143b871b484b143b1b781b451b051b741)) = box27970_13_gram110_run0 := by decide +kernel

private theorem box27970_13_gram110_run : box27970_13_gram102_right.bind (run row27970Orientation.signs 14 0xb78171b4b274b78171b4b78143b871b484b143b1b781b451b051b741) = box27970_13_gram110_run0 :=
  box27970_13_gram110_run0_eq

private def box27970_13_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram110_run0 0 0 3 11 (-84331571393968) false).map Grid.toRows)
private def box27970_13_gram110_left : Option (Grid 12) := box27970_13_gram110_leftRows.map Grid.ofRows
private theorem box27970_13_gram110_left_eq : splitChild? row27970Orientation.signs box27970_13_gram110_run0 0 0 3 11 (-84331571393968) false = box27970_13_gram110_left := by decide +kernel

private def box27970_13_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram110_run0 0 0 3 11 (-84331571393968) true).map Grid.toRows)
private def box27970_13_gram110_right : Option (Grid 12) := box27970_13_gram110_rightRows.map Grid.ofRows
private theorem box27970_13_gram110_right_eq : splitChild? row27970Orientation.signs box27970_13_gram110_run0 0 0 3 11 (-84331571393968) true = box27970_13_gram110_right := by decide +kernel

private def box27970_13_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram110_left.bind (run row27970Orientation.signs 16 0xa8b9ba5363b992b7a39596b495b3534197b894b843b898b391b3b04343b18271))).map Grid.toRows)
private def box27970_13_gram111_run0 : Option (Grid 12) := box27970_13_gram111_run0Rows.map Grid.ofRows
private theorem box27970_13_gram111_run0_eq : (box27970_13_gram110_left.bind (run row27970Orientation.signs 16 0xa8b9ba5363b992b7a39596b495b3534197b894b843b898b391b3b04343b18271)) = box27970_13_gram111_run0 := by decide +kernel

private theorem box27970_13_gram111_run : box27970_13_gram110_left.bind (run row27970Orientation.signs 16 0xa8b9ba5363b992b7a39596b495b3534197b894b843b898b391b3b04343b18271) = box27970_13_gram111_run0 :=
  box27970_13_gram111_run0_eq

private def box27970_13_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram111_run0 0 0 1 11 (103042240583208) false).map Grid.toRows)
private def box27970_13_gram111_left : Option (Grid 12) := box27970_13_gram111_leftRows.map Grid.ofRows
private theorem box27970_13_gram111_left_eq : splitChild? row27970Orientation.signs box27970_13_gram111_run0 0 0 1 11 (103042240583208) false = box27970_13_gram111_left := by decide +kernel

private def box27970_13_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram111_run0 0 0 1 11 (103042240583208) true).map Grid.toRows)
private def box27970_13_gram111_right : Option (Grid 12) := box27970_13_gram111_rightRows.map Grid.ofRows
private theorem box27970_13_gram111_right_eq : splitChild? row27970Orientation.signs box27970_13_gram111_run0 0 0 1 11 (103042240583208) true = box27970_13_gram111_right := by decide +kernel

private def box27970_13_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram111_left.bind (run row27970Orientation.signs 32 0x21a9a2b692b6b2a6a1b491b3a25391b2ba6252b1b2719271ba402130a3b95297b2a692a532a571b4a184ba93a253a053a062a35252b1b7813250ba402130a3b95297b2a692a532a571b460b4a253a06252b1927121b0ba903250ba40a3b997b864a85297b2a692a5a2536053a06252b1b781927121b0ba403210a8b997b85297b2a692a532a565b471b4a2536053a06252b1b781927121b0ba40321097b864a85297b2a692a532a565b471b4a2536053a06252b1b781927121b03270a8b997b873b864a85287b2a692a665b471b470b465b3ba53a2539253a05390536053a06270b1b781827175413270a8b963b973b864a882b75287a895a39596b465b482b471b470b495b385b365b3ba53a253605385b170b1b7818271b74175415341403142b094b843b864a8528785b465b463b481b471b4b27464b375b184b143b142b150b140b1b451b741b031))).map Grid.toRows)
private def box27970_13_gram112_run0 : Option (Grid 12) := box27970_13_gram112_run0Rows.map Grid.ofRows
private theorem box27970_13_gram112_run0_eq : (box27970_13_gram111_left.bind (run row27970Orientation.signs 32 0x21a9a2b692b6b2a6a1b491b3a25391b2ba6252b1b2719271ba402130a3b95297b2a692a532a571b4a184ba93a253a053a062a35252b1b7813250ba402130a3b95297b2a692a532a571b460b4a253a06252b1927121b0ba903250ba40a3b997b864a85297b2a692a5a2536053a06252b1b781927121b0ba403210a8b997b85297b2a692a532a565b471b4a2536053a06252b1b781927121b0ba40321097b864a85297b2a692a532a565b471b4a2536053a06252b1b781927121b03270a8b997b873b864a85287b2a692a665b471b470b465b3ba53a2539253a05390536053a06270b1b781827175413270a8b963b973b864a882b75287a895a39596b465b482b471b470b495b385b365b3ba53a253605385b170b1b7818271b74175415341403142b094b843b864a8528785b465b463b481b471b4b27464b375b184b143b142b150b140b1b451b741b031)) = box27970_13_gram112_run0 := by decide +kernel

private def box27970_13_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram112_run0.bind (run row27970Orientation.signs 32 0x21a9a2b692b6b2a6a1b491b3a25391b2ba6252b1b2719271ba402130a3b95297b2a692a532a571b4a184ba93a253a053a062a35252b1b7813250ba402130a3b95297b2a692a532a571b460b4a253a06252b1927121b0ba903250ba40a3b997b864a85297b2a692a5a2536053a06252b1b781927121b0ba403210a8b997b85297b2a692a532a565b471b4a2536053a06252b1b781927121b0ba40321097b864a85297b2a692a532a565b471b4a2536053a06252b1b781927121b03270a8b997b873b864a85287b2a692a665b471b470b465b3ba53a2539253a05390536053a06270b1b781827175413270a8b963b973b864a882b75287a895a39596b465b482b471b470b495b385b365b3))).map Grid.toRows)
private def box27970_13_gram112_run32 : Option (Grid 12) := box27970_13_gram112_run32Rows.map Grid.ofRows
private theorem box27970_13_gram112_run32_eq : (box27970_13_gram112_run0.bind (run row27970Orientation.signs 32 0x21a9a2b692b6b2a6a1b491b3a25391b2ba6252b1b2719271ba402130a3b95297b2a692a532a571b4a184ba93a253a053a062a35252b1b7813250ba402130a3b95297b2a692a532a571b460b4a253a06252b1927121b0ba903250ba40a3b997b864a85297b2a692a5a2536053a06252b1b781927121b0ba403210a8b997b85297b2a692a532a565b471b4a2536053a06252b1b781927121b0ba40321097b864a85297b2a692a532a565b471b4a2536053a06252b1b781927121b03270a8b997b873b864a85287b2a692a665b471b470b465b3ba53a2539253a05390536053a06270b1b781827175413270a8b963b973b864a882b75287a895a39596b465b482b471b470b495b385b365b3)) = box27970_13_gram112_run32 := by decide +kernel

private def box27970_13_gram112_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram112_run32.bind (run row27970Orientation.signs 32 0x21a9a2b692b6b2a6a1b491b3a25391b2ba6252b1b2719271ba402130a3b95297b2a692a532a571b4a184ba93a253a053a062a35252b1b7813250ba402130a3b95297b2a692a532a571b460b4a253a06252b1927121b0ba903250ba40a3b997b864a85297b2a692a5a2536053a06252b1b781927121b0ba403210a8b997b85297b2a692a532a565b471b4a2536053a06252b1b781927121b0ba40321097b864a85297b2a692a532a565b471b4a2536053a06252b1b781927121b03270a8b997b873b864a85287b2a692a6))).map Grid.toRows)
private def box27970_13_gram112_run64 : Option (Grid 12) := box27970_13_gram112_run64Rows.map Grid.ofRows
private theorem box27970_13_gram112_run64_eq : (box27970_13_gram112_run32.bind (run row27970Orientation.signs 32 0x21a9a2b692b6b2a6a1b491b3a25391b2ba6252b1b2719271ba402130a3b95297b2a692a532a571b4a184ba93a253a053a062a35252b1b7813250ba402130a3b95297b2a692a532a571b460b4a253a06252b1927121b0ba903250ba40a3b997b864a85297b2a692a5a2536053a06252b1b781927121b0ba403210a8b997b85297b2a692a532a565b471b4a2536053a06252b1b781927121b0ba40321097b864a85297b2a692a532a565b471b4a2536053a06252b1b781927121b03270a8b997b873b864a85287b2a692a6)) = box27970_13_gram112_run64 := by decide +kernel

private def box27970_13_gram112_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram112_run64.bind (run row27970Orientation.signs 32 0x21a9a2b692b6b2a6a1b491b3a25391b2ba6252b1b2719271ba402130a3b95297b2a692a532a571b4a184ba93a253a053a062a35252b1b7813250ba402130a3b95297b2a692a532a571b460b4a253a06252b1927121b0ba903250ba40a3b997b864a85297b2a692a5a2536053a06252b1b781927121b0ba403210a8b997b85297b2a692a532a565b471b4))).map Grid.toRows)
private def box27970_13_gram112_run96 : Option (Grid 12) := box27970_13_gram112_run96Rows.map Grid.ofRows
private theorem box27970_13_gram112_run96_eq : (box27970_13_gram112_run64.bind (run row27970Orientation.signs 32 0x21a9a2b692b6b2a6a1b491b3a25391b2ba6252b1b2719271ba402130a3b95297b2a692a532a571b4a184ba93a253a053a062a35252b1b7813250ba402130a3b95297b2a692a532a571b460b4a253a06252b1927121b0ba903250ba40a3b997b864a85297b2a692a5a2536053a06252b1b781927121b0ba403210a8b997b85297b2a692a532a565b471b4)) = box27970_13_gram112_run96 := by decide +kernel

private def box27970_13_gram112_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram112_run96.bind (run row27970Orientation.signs 32 0x21a9a2b692b6b2a6a1b491b3a25391b2ba6252b1b2719271ba402130a3b95297b2a692a532a571b4a184ba93a253a053a062a35252b1b7813250ba402130a3b95297b2a692a532a571b4))).map Grid.toRows)
private def box27970_13_gram112_run128 : Option (Grid 12) := box27970_13_gram112_run128Rows.map Grid.ofRows
private theorem box27970_13_gram112_run128_eq : (box27970_13_gram112_run96.bind (run row27970Orientation.signs 32 0x21a9a2b692b6b2a6a1b491b3a25391b2ba6252b1b2719271ba402130a3b95297b2a692a532a571b4a184ba93a253a053a062a35252b1b7813250ba402130a3b95297b2a692a532a571b4)) = box27970_13_gram112_run128 := by decide +kernel

private def box27970_13_gram112_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram112_run128.bind (run row27970Orientation.signs 5 0x21a9a2b692b6b2a6a1b4))).map Grid.toRows)
private def box27970_13_gram112_run160 : Option (Grid 12) := box27970_13_gram112_run160Rows.map Grid.ofRows
private theorem box27970_13_gram112_run160_eq : (box27970_13_gram112_run128.bind (run row27970Orientation.signs 5 0x21a9a2b692b6b2a6a1b4)) = box27970_13_gram112_run160 := by decide +kernel

private theorem box27970_13_gram112_run : box27970_13_gram111_left.bind (run row27970Orientation.signs 165 0x21a9a2b692b6b2a6a1b491b3a25391b2ba6252b1b2719271ba402130a3b95297b2a692a532a571b4a184ba93a253a053a062a35252b1b7813250ba402130a3b95297b2a692a532a571b460b4a253a06252b1927121b0ba903250ba40a3b997b864a85297b2a692a5a2536053a06252b1b781927121b0ba403210a8b997b85297b2a692a532a565b471b4a2536053a06252b1b781927121b0ba40321097b864a85297b2a692a532a565b471b4a2536053a06252b1b781927121b03270a8b997b873b864a85287b2a692a665b471b470b465b3ba53a2539253a05390536053a06270b1b781827175413270a8b963b973b864a882b75287a895a39596b465b482b471b470b495b385b365b3ba53a253605385b170b1b7818271b74175415341403142b094b843b864a8528785b465b463b481b471b4b27464b375b184b143b142b150b140b1b451b741b031) = box27970_13_gram112_run160 :=
  run_from_eq row27970Orientation.signs 32 133 0x21a9a2b692b6b2a6a1b491b3a25391b2ba6252b1b2719271ba402130a3b95297b2a692a532a571b4a184ba93a253a053a062a35252b1b7813250ba402130a3b95297b2a692a532a571b460b4a253a06252b1927121b0ba903250ba40a3b997b864a85297b2a692a5a2536053a06252b1b781927121b0ba403210a8b997b85297b2a692a532a565b471b4a2536053a06252b1b781927121b0ba40321097b864a85297b2a692a532a565b471b4a2536053a06252b1b781927121b03270a8b997b873b864a85287b2a692a665b471b470b465b3ba53a2539253a05390536053a06270b1b781827175413270a8b963b973b864a882b75287a895a39596b465b482b471b470b495b385b365b3ba53a253605385b170b1b7818271b74175415341403142b094b843b864a8528785b465b463b481b471b4b27464b375b184b143b142b150b140b1b451b741b031 box27970_13_gram112_run0_eq (run_from_eq row27970Orientation.signs 32 101 0x21a9a2b692b6b2a6a1b491b3a25391b2ba6252b1b2719271ba402130a3b95297b2a692a532a571b4a184ba93a253a053a062a35252b1b7813250ba402130a3b95297b2a692a532a571b460b4a253a06252b1927121b0ba903250ba40a3b997b864a85297b2a692a5a2536053a06252b1b781927121b0ba403210a8b997b85297b2a692a532a565b471b4a2536053a06252b1b781927121b0ba40321097b864a85297b2a692a532a565b471b4a2536053a06252b1b781927121b03270a8b997b873b864a85287b2a692a665b471b470b465b3ba53a2539253a05390536053a06270b1b781827175413270a8b963b973b864a882b75287a895a39596b465b482b471b470b495b385b365b3 box27970_13_gram112_run32_eq (run_from_eq row27970Orientation.signs 32 69 0x21a9a2b692b6b2a6a1b491b3a25391b2ba6252b1b2719271ba402130a3b95297b2a692a532a571b4a184ba93a253a053a062a35252b1b7813250ba402130a3b95297b2a692a532a571b460b4a253a06252b1927121b0ba903250ba40a3b997b864a85297b2a692a5a2536053a06252b1b781927121b0ba403210a8b997b85297b2a692a532a565b471b4a2536053a06252b1b781927121b0ba40321097b864a85297b2a692a532a565b471b4a2536053a06252b1b781927121b03270a8b997b873b864a85287b2a692a6 box27970_13_gram112_run64_eq (run_from_eq row27970Orientation.signs 32 37 0x21a9a2b692b6b2a6a1b491b3a25391b2ba6252b1b2719271ba402130a3b95297b2a692a532a571b4a184ba93a253a053a062a35252b1b7813250ba402130a3b95297b2a692a532a571b460b4a253a06252b1927121b0ba903250ba40a3b997b864a85297b2a692a5a2536053a06252b1b781927121b0ba403210a8b997b85297b2a692a532a565b471b4 box27970_13_gram112_run96_eq (run_from_eq row27970Orientation.signs 32 5 0x21a9a2b692b6b2a6a1b491b3a25391b2ba6252b1b2719271ba402130a3b95297b2a692a532a571b4a184ba93a253a053a062a35252b1b7813250ba402130a3b95297b2a692a532a571b4 box27970_13_gram112_run128_eq (box27970_13_gram112_run160_eq)))))

def box27970_13_gram112 : Tree 12 := .close 165 0x21a9a2b692b6b2a6a1b491b3a25391b2ba6252b1b2719271ba402130a3b95297b2a692a532a571b4a184ba93a253a053a062a35252b1b7813250ba402130a3b95297b2a692a532a571b460b4a253a06252b1927121b0ba903250ba40a3b997b864a85297b2a692a5a2536053a06252b1b781927121b0ba403210a8b997b85297b2a692a532a565b471b4a2536053a06252b1b781927121b0ba40321097b864a85297b2a692a532a565b471b4a2536053a06252b1b781927121b03270a8b997b873b864a85287b2a692a665b471b470b465b3ba53a2539253a05390536053a06270b1b781827175413270a8b963b973b864a882b75287a895a39596b465b482b471b470b495b385b365b3ba53a253605385b170b1b7818271b74175415341403142b094b843b864a8528785b465b463b481b471b4b27464b375b184b143b142b150b140b1b451b741b031
private theorem box27970_13_gram112_checked : box27970_13_gram112.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram111_left = true :=
  Tree.checkToFrom_close_eq box27970_13_gram112_run (by decide +kernel)

private def box27970_13_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram111_right.bind (run row27970Orientation.signs 1 0x41b5))).map Grid.toRows)
private def box27970_13_gram113_run0 : Option (Grid 12) := box27970_13_gram113_run0Rows.map Grid.ofRows
private theorem box27970_13_gram113_run0_eq : (box27970_13_gram111_right.bind (run row27970Orientation.signs 1 0x41b5)) = box27970_13_gram113_run0 := by decide +kernel

private theorem box27970_13_gram113_run : box27970_13_gram111_right.bind (run row27970Orientation.signs 1 0x41b5) = box27970_13_gram113_run0 :=
  box27970_13_gram113_run0_eq

def box27970_13_gram113 : Tree 12 := .close 1 0x41b5
private theorem box27970_13_gram113_checked : box27970_13_gram113.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram111_right = true :=
  Tree.checkToFrom_close_eq box27970_13_gram113_run (by decide +kernel)

def box27970_13_gram111 : Tree 12 := .split 16 0xa8b9ba5363b992b7a39596b495b3534197b894b843b898b391b3b04343b18271 1 11 (103042240583208) box27970_13_gram112 box27970_13_gram113
private theorem box27970_13_gram111_checked : box27970_13_gram111.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram110_left = true :=
  Tree.checkToFrom_split_eq box27970_13_gram111_run box27970_13_gram111_left_eq box27970_13_gram111_right_eq box27970_13_gram112_checked box27970_13_gram113_checked

private def box27970_13_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram110_right.bind (run row27970Orientation.signs 7 0xa39595b35341b03143b898b3b043))).map Grid.toRows)
private def box27970_13_gram114_run0 : Option (Grid 12) := box27970_13_gram114_run0Rows.map Grid.ofRows
private theorem box27970_13_gram114_run0_eq : (box27970_13_gram110_right.bind (run row27970Orientation.signs 7 0xa39595b35341b03143b898b3b043)) = box27970_13_gram114_run0 := by decide +kernel

private theorem box27970_13_gram114_run : box27970_13_gram110_right.bind (run row27970Orientation.signs 7 0xa39595b35341b03143b898b3b043) = box27970_13_gram114_run0 :=
  box27970_13_gram114_run0_eq

private def box27970_13_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram114_run0 0 0 1 11 (103042240583208) false).map Grid.toRows)
private def box27970_13_gram114_left : Option (Grid 12) := box27970_13_gram114_leftRows.map Grid.ofRows
private theorem box27970_13_gram114_left_eq : splitChild? row27970Orientation.signs box27970_13_gram114_run0 0 0 1 11 (103042240583208) false = box27970_13_gram114_left := by decide +kernel

private def box27970_13_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram114_run0 0 0 1 11 (103042240583208) true).map Grid.toRows)
private def box27970_13_gram114_right : Option (Grid 12) := box27970_13_gram114_rightRows.map Grid.ofRows
private theorem box27970_13_gram114_right_eq : splitChild? row27970Orientation.signs box27970_13_gram114_run0 0 0 1 11 (103042240583208) true = box27970_13_gram114_right := by decide +kernel

private def box27970_13_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram114_left.bind (run row27970Orientation.signs 32 0xb0a4ba93a062a35252b1a281b27121b03210a8b9a3b952a95297a2b6b2a6ba62a281b2719271827121b0ba4097b8b2a692a571b4a1845274ba53a053a06252b142b160b1b781a281827121b0a8b961a8b2a692a6a39596b471b4a19495b391b3ba53a253ba4352b1b781b741534152b021b03210a8b994b891b861b8a39571b46184b27495b381b3ba53ba4375b184b153b143b142b150b140b1b451b741b03121b0))).map Grid.toRows)
private def box27970_13_gram115_run0 : Option (Grid 12) := box27970_13_gram115_run0Rows.map Grid.ofRows
private theorem box27970_13_gram115_run0_eq : (box27970_13_gram114_left.bind (run row27970Orientation.signs 32 0xb0a4ba93a062a35252b1a281b27121b03210a8b9a3b952a95297a2b6b2a6ba62a281b2719271827121b0ba4097b8b2a692a571b4a1845274ba53a053a06252b142b160b1b781a281827121b0a8b961a8b2a692a6a39596b471b4a19495b391b3ba53a253ba4352b1b781b741534152b021b03210a8b994b891b861b8a39571b46184b27495b381b3ba53ba4375b184b153b143b142b150b140b1b451b741b03121b0)) = box27970_13_gram115_run0 := by decide +kernel

private def box27970_13_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram115_run0.bind (run row27970Orientation.signs 32 0xb0a4ba93a062a35252b1a281b27121b03210a8b9a3b952a95297a2b6b2a6ba62a281b2719271827121b0ba4097b8b2a692a571b4a1845274ba53a053a06252b142b160b1b781a281827121b0a8b961a8b2a692a6a39596b471b4a19495b391b3ba53))).map Grid.toRows)
private def box27970_13_gram115_run32 : Option (Grid 12) := box27970_13_gram115_run32Rows.map Grid.ofRows
private theorem box27970_13_gram115_run32_eq : (box27970_13_gram115_run0.bind (run row27970Orientation.signs 32 0xb0a4ba93a062a35252b1a281b27121b03210a8b9a3b952a95297a2b6b2a6ba62a281b2719271827121b0ba4097b8b2a692a571b4a1845274ba53a053a06252b142b160b1b781a281827121b0a8b961a8b2a692a6a39596b471b4a19495b391b3ba53)) = box27970_13_gram115_run32 := by decide +kernel

private def box27970_13_gram115_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram115_run32.bind (run row27970Orientation.signs 17 0xb0a4ba93a062a35252b1a281b27121b03210a8b9a3b952a95297a2b6b2a6ba62a281))).map Grid.toRows)
private def box27970_13_gram115_run64 : Option (Grid 12) := box27970_13_gram115_run64Rows.map Grid.ofRows
private theorem box27970_13_gram115_run64_eq : (box27970_13_gram115_run32.bind (run row27970Orientation.signs 17 0xb0a4ba93a062a35252b1a281b27121b03210a8b9a3b952a95297a2b6b2a6ba62a281)) = box27970_13_gram115_run64 := by decide +kernel

private theorem box27970_13_gram115_run : box27970_13_gram114_left.bind (run row27970Orientation.signs 81 0xb0a4ba93a062a35252b1a281b27121b03210a8b9a3b952a95297a2b6b2a6ba62a281b2719271827121b0ba4097b8b2a692a571b4a1845274ba53a053a06252b142b160b1b781a281827121b0a8b961a8b2a692a6a39596b471b4a19495b391b3ba53a253ba4352b1b781b741534152b021b03210a8b994b891b861b8a39571b46184b27495b381b3ba53ba4375b184b153b143b142b150b140b1b451b741b03121b0) = box27970_13_gram115_run64 :=
  run_from_eq row27970Orientation.signs 32 49 0xb0a4ba93a062a35252b1a281b27121b03210a8b9a3b952a95297a2b6b2a6ba62a281b2719271827121b0ba4097b8b2a692a571b4a1845274ba53a053a06252b142b160b1b781a281827121b0a8b961a8b2a692a6a39596b471b4a19495b391b3ba53a253ba4352b1b781b741534152b021b03210a8b994b891b861b8a39571b46184b27495b381b3ba53ba4375b184b153b143b142b150b140b1b451b741b03121b0 box27970_13_gram115_run0_eq (run_from_eq row27970Orientation.signs 32 17 0xb0a4ba93a062a35252b1a281b27121b03210a8b9a3b952a95297a2b6b2a6ba62a281b2719271827121b0ba4097b8b2a692a571b4a1845274ba53a053a06252b142b160b1b781a281827121b0a8b961a8b2a692a6a39596b471b4a19495b391b3ba53 box27970_13_gram115_run32_eq (box27970_13_gram115_run64_eq))

def box27970_13_gram115 : Tree 12 := .close 81 0xb0a4ba93a062a35252b1a281b27121b03210a8b9a3b952a95297a2b6b2a6ba62a281b2719271827121b0ba4097b8b2a692a571b4a1845274ba53a053a06252b142b160b1b781a281827121b0a8b961a8b2a692a6a39596b471b4a19495b391b3ba53a253ba4352b1b781b741534152b021b03210a8b994b891b861b8a39571b46184b27495b381b3ba53ba4375b184b153b143b142b150b140b1b451b741b03121b0
private theorem box27970_13_gram115_checked : box27970_13_gram115.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram114_left = true :=
  Tree.checkToFrom_close_eq box27970_13_gram115_run (by decide +kernel)

private def box27970_13_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram114_right.bind (run row27970Orientation.signs 1 0x41b5))).map Grid.toRows)
private def box27970_13_gram116_run0 : Option (Grid 12) := box27970_13_gram116_run0Rows.map Grid.ofRows
private theorem box27970_13_gram116_run0_eq : (box27970_13_gram114_right.bind (run row27970Orientation.signs 1 0x41b5)) = box27970_13_gram116_run0 := by decide +kernel

private theorem box27970_13_gram116_run : box27970_13_gram114_right.bind (run row27970Orientation.signs 1 0x41b5) = box27970_13_gram116_run0 :=
  box27970_13_gram116_run0_eq

def box27970_13_gram116 : Tree 12 := .close 1 0x41b5
private theorem box27970_13_gram116_checked : box27970_13_gram116.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram114_right = true :=
  Tree.checkToFrom_close_eq box27970_13_gram116_run (by decide +kernel)

def box27970_13_gram114 : Tree 12 := .split 7 0xa39595b35341b03143b898b3b043 1 11 (103042240583208) box27970_13_gram115 box27970_13_gram116
private theorem box27970_13_gram114_checked : box27970_13_gram114.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram110_right = true :=
  Tree.checkToFrom_split_eq box27970_13_gram114_run box27970_13_gram114_left_eq box27970_13_gram114_right_eq box27970_13_gram115_checked box27970_13_gram116_checked

def box27970_13_gram110 : Tree 12 := .split 14 0xb78171b4b274b78171b4b78143b871b484b143b1b781b451b051b741 3 11 (-84331571393968) box27970_13_gram111 box27970_13_gram114
private theorem box27970_13_gram110_checked : box27970_13_gram110.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram102_right = true :=
  Tree.checkToFrom_split_eq box27970_13_gram110_run box27970_13_gram110_left_eq box27970_13_gram110_right_eq box27970_13_gram111_checked box27970_13_gram114_checked

def box27970_13_gram102 : Tree 12 := .split 1 0x43b8 1 11 (92276533657368) box27970_13_gram103 box27970_13_gram110
theorem box27970_13_gram102_checked : box27970_13_gram102.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram84_right = true :=
  Tree.checkToFrom_split_eq box27970_13_gram102_run box27970_13_gram102_left_eq box27970_13_gram102_right_eq box27970_13_gram103_checked box27970_13_gram110_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
