module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box14.Bounds

/-! # Gram checks for row 27970 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram6_right.bind (run row27970Orientation.signs 4 0x63b975b4b781b451))).map Grid.toRows)
private def box27970_14_gram30_run0 : Option (Grid 12) := box27970_14_gram30_run0Rows.map Grid.ofRows
private theorem box27970_14_gram30_run0_eq : (box27970_14_gram6_right.bind (run row27970Orientation.signs 4 0x63b975b4b781b451)) = box27970_14_gram30_run0 := by decide +kernel

private theorem box27970_14_gram30_run : box27970_14_gram6_right.bind (run row27970Orientation.signs 4 0x63b975b4b781b451) = box27970_14_gram30_run0 :=
  box27970_14_gram30_run0_eq

private def box27970_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram30_run0 0 0 3 11 (-140712780509107) false).map Grid.toRows)
private def box27970_14_gram30_left : Option (Grid 12) := box27970_14_gram30_leftRows.map Grid.ofRows
private theorem box27970_14_gram30_left_eq : splitChild? row27970Orientation.signs box27970_14_gram30_run0 0 0 3 11 (-140712780509107) false = box27970_14_gram30_left := by decide +kernel

private def box27970_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram30_run0 0 0 3 11 (-140712780509107) true).map Grid.toRows)
private def box27970_14_gram30_right : Option (Grid 12) := box27970_14_gram30_rightRows.map Grid.ofRows
private theorem box27970_14_gram30_right_eq : splitChild? row27970Orientation.signs box27970_14_gram30_run0 0 0 3 11 (-140712780509107) true = box27970_14_gram30_right := by decide +kernel

private def box27970_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram30_left.bind (run row27970Orientation.signs 32 0x40a990a49083a062a231803194b02190925032509230a3b960b952b621b692a6a18696b365b361b38193b08390835273ba63a25360b2a891803140313250a3b963b973b852b6a186a89585b475b463b498b396b365b361b3859381939183b2735273ba63846350b1b781b3415341325063b943b8a39598b352b391b3a89381939683b083527343b18091b341534163b973b843b896a563b498b365b391b353b143b150b1b031))).map Grid.toRows)
private def box27970_14_gram31_run0 : Option (Grid 12) := box27970_14_gram31_run0Rows.map Grid.ofRows
private theorem box27970_14_gram31_run0_eq : (box27970_14_gram30_left.bind (run row27970Orientation.signs 32 0x40a990a49083a062a231803194b02190925032509230a3b960b952b621b692a6a18696b365b361b38193b08390835273ba63a25360b2a891803140313250a3b963b973b852b6a186a89585b475b463b498b396b365b361b3859381939183b2735273ba63846350b1b781b3415341325063b943b8a39598b352b391b3a89381939683b083527343b18091b341534163b973b843b896a563b498b365b391b353b143b150b1b031)) = box27970_14_gram31_run0 := by decide +kernel

private def box27970_14_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram31_run0.bind (run row27970Orientation.signs 32 0x40a990a49083a062a231803194b02190925032509230a3b960b952b621b692a6a18696b365b361b38193b08390835273ba63a25360b2a891803140313250a3b963b973b852b6a186a89585b475b463b498b396b365b361b3859381939183b2735273ba638463))).map Grid.toRows)
private def box27970_14_gram31_run32 : Option (Grid 12) := box27970_14_gram31_run32Rows.map Grid.ofRows
private theorem box27970_14_gram31_run32_eq : (box27970_14_gram31_run0.bind (run row27970Orientation.signs 32 0x40a990a49083a062a231803194b02190925032509230a3b960b952b621b692a6a18696b365b361b38193b08390835273ba63a25360b2a891803140313250a3b963b973b852b6a186a89585b475b463b498b396b365b361b3859381939183b2735273ba638463)) = box27970_14_gram31_run32 := by decide +kernel

private def box27970_14_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram31_run32.bind (run row27970Orientation.signs 19 0x40a990a49083a062a231803194b02190925032509230a3b960b952b621b692a6a18696b365b3))).map Grid.toRows)
private def box27970_14_gram31_run64 : Option (Grid 12) := box27970_14_gram31_run64Rows.map Grid.ofRows
private theorem box27970_14_gram31_run64_eq : (box27970_14_gram31_run32.bind (run row27970Orientation.signs 19 0x40a990a49083a062a231803194b02190925032509230a3b960b952b621b692a6a18696b365b3)) = box27970_14_gram31_run64 := by decide +kernel

private theorem box27970_14_gram31_run : box27970_14_gram30_left.bind (run row27970Orientation.signs 83 0x40a990a49083a062a231803194b02190925032509230a3b960b952b621b692a6a18696b365b361b38193b08390835273ba63a25360b2a891803140313250a3b963b973b852b6a186a89585b475b463b498b396b365b361b3859381939183b2735273ba63846350b1b781b3415341325063b943b8a39598b352b391b3a89381939683b083527343b18091b341534163b973b843b896a563b498b365b391b353b143b150b1b031) = box27970_14_gram31_run64 :=
  run_from_eq row27970Orientation.signs 32 51 0x40a990a49083a062a231803194b02190925032509230a3b960b952b621b692a6a18696b365b361b38193b08390835273ba63a25360b2a891803140313250a3b963b973b852b6a186a89585b475b463b498b396b365b361b3859381939183b2735273ba63846350b1b781b3415341325063b943b8a39598b352b391b3a89381939683b083527343b18091b341534163b973b843b896a563b498b365b391b353b143b150b1b031 box27970_14_gram31_run0_eq (run_from_eq row27970Orientation.signs 32 19 0x40a990a49083a062a231803194b02190925032509230a3b960b952b621b692a6a18696b365b361b38193b08390835273ba63a25360b2a891803140313250a3b963b973b852b6a186a89585b475b463b498b396b365b361b3859381939183b2735273ba638463 box27970_14_gram31_run32_eq (box27970_14_gram31_run64_eq))

def box27970_14_gram31 : Tree 12 := .close 83 0x40a990a49083a062a231803194b02190925032509230a3b960b952b621b692a6a18696b365b361b38193b08390835273ba63a25360b2a891803140313250a3b963b973b852b6a186a89585b475b463b498b396b365b361b3859381939183b2735273ba63846350b1b781b3415341325063b943b8a39598b352b391b3a89381939683b083527343b18091b341534163b973b843b896a563b498b365b391b353b143b150b1b031
private theorem box27970_14_gram31_checked : box27970_14_gram31.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box27970_14_gram31_run (by decide +kernel)

private def box27970_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram30_right.bind (run row27970Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27970_14_gram32_run0 : Option (Grid 12) := box27970_14_gram32_run0Rows.map Grid.ofRows
private theorem box27970_14_gram32_run0_eq : (box27970_14_gram30_right.bind (run row27970Orientation.signs 1 0x98b3)) = box27970_14_gram32_run0 := by decide +kernel

private theorem box27970_14_gram32_run : box27970_14_gram30_right.bind (run row27970Orientation.signs 1 0x98b3) = box27970_14_gram32_run0 :=
  box27970_14_gram32_run0_eq

private def box27970_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram32_run0 0 0 1 11 (67585464764402) false).map Grid.toRows)
private def box27970_14_gram32_left : Option (Grid 12) := box27970_14_gram32_leftRows.map Grid.ofRows
private theorem box27970_14_gram32_left_eq : splitChild? row27970Orientation.signs box27970_14_gram32_run0 0 0 1 11 (67585464764402) false = box27970_14_gram32_left := by decide +kernel

private def box27970_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram32_run0 0 0 1 11 (67585464764402) true).map Grid.toRows)
private def box27970_14_gram32_right : Option (Grid 12) := box27970_14_gram32_rightRows.map Grid.ofRows
private theorem box27970_14_gram32_right_eq : splitChild? row27970Orientation.signs box27970_14_gram32_run0 0 0 1 11 (67585464764402) true = box27970_14_gram32_right := by decide +kernel

private def box27970_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram32_left.bind (run row27970Orientation.signs 2 0xa893b451))).map Grid.toRows)
private def box27970_14_gram33_run0 : Option (Grid 12) := box27970_14_gram33_run0Rows.map Grid.ofRows
private theorem box27970_14_gram33_run0_eq : (box27970_14_gram32_left.bind (run row27970Orientation.signs 2 0xa893b451)) = box27970_14_gram33_run0 := by decide +kernel

private theorem box27970_14_gram33_run : box27970_14_gram32_left.bind (run row27970Orientation.signs 2 0xa893b451) = box27970_14_gram33_run0 :=
  box27970_14_gram33_run0_eq

private def box27970_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram33_run0 0 0 3 11 (-129883336254858) false).map Grid.toRows)
private def box27970_14_gram33_left : Option (Grid 12) := box27970_14_gram33_leftRows.map Grid.ofRows
private theorem box27970_14_gram33_left_eq : splitChild? row27970Orientation.signs box27970_14_gram33_run0 0 0 3 11 (-129883336254858) false = box27970_14_gram33_left := by decide +kernel

private def box27970_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram33_run0 0 0 3 11 (-129883336254858) true).map Grid.toRows)
private def box27970_14_gram33_right : Option (Grid 12) := box27970_14_gram33_rightRows.map Grid.ofRows
private theorem box27970_14_gram33_right_eq : splitChild? row27970Orientation.signs box27970_14_gram33_run0 0 0 3 11 (-129883336254858) true = box27970_14_gram33_right := by decide +kernel

private def box27970_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram33_left.bind (run row27970Orientation.signs 32 0xa3b9a062ba63a253a05360b2b2612130a3b961b4ba935273ba6364b13250a3b960b973b8528752b6a186a89575b496b365b361b3b0839083ba6350b1b781827163b9a39580b385938193a0939683b08390838091534143b863b498b391b343b1b031))).map Grid.toRows)
private def box27970_14_gram34_run0 : Option (Grid 12) := box27970_14_gram34_run0Rows.map Grid.ofRows
private theorem box27970_14_gram34_run0_eq : (box27970_14_gram33_left.bind (run row27970Orientation.signs 32 0xa3b9a062ba63a253a05360b2b2612130a3b961b4ba935273ba6364b13250a3b960b973b8528752b6a186a89575b496b365b361b3b0839083ba6350b1b781827163b9a39580b385938193a0939683b08390838091534143b863b498b391b343b1b031)) = box27970_14_gram34_run0 := by decide +kernel

private def box27970_14_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram34_run0.bind (run row27970Orientation.signs 17 0xa3b9a062ba63a253a05360b2b2612130a3b961b4ba935273ba6364b13250a3b960b9))).map Grid.toRows)
private def box27970_14_gram34_run32 : Option (Grid 12) := box27970_14_gram34_run32Rows.map Grid.ofRows
private theorem box27970_14_gram34_run32_eq : (box27970_14_gram34_run0.bind (run row27970Orientation.signs 17 0xa3b9a062ba63a253a05360b2b2612130a3b961b4ba935273ba6364b13250a3b960b9)) = box27970_14_gram34_run32 := by decide +kernel

private theorem box27970_14_gram34_run : box27970_14_gram33_left.bind (run row27970Orientation.signs 49 0xa3b9a062ba63a253a05360b2b2612130a3b961b4ba935273ba6364b13250a3b960b973b8528752b6a186a89575b496b365b361b3b0839083ba6350b1b781827163b9a39580b385938193a0939683b08390838091534143b863b498b391b343b1b031) = box27970_14_gram34_run32 :=
  run_from_eq row27970Orientation.signs 32 17 0xa3b9a062ba63a253a05360b2b2612130a3b961b4ba935273ba6364b13250a3b960b973b8528752b6a186a89575b496b365b361b3b0839083ba6350b1b781827163b9a39580b385938193a0939683b08390838091534143b863b498b391b343b1b031 box27970_14_gram34_run0_eq (box27970_14_gram34_run32_eq)

private def box27970_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram34_run32 0 0 1 11 (61117614346786) false).map Grid.toRows)
private def box27970_14_gram34_left : Option (Grid 12) := box27970_14_gram34_leftRows.map Grid.ofRows
private theorem box27970_14_gram34_left_eq : splitChild? row27970Orientation.signs box27970_14_gram34_run32 0 0 1 11 (61117614346786) false = box27970_14_gram34_left := by decide +kernel

private def box27970_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram34_run32 0 0 1 11 (61117614346786) true).map Grid.toRows)
private def box27970_14_gram34_right : Option (Grid 12) := box27970_14_gram34_rightRows.map Grid.ofRows
private theorem box27970_14_gram34_right_eq : splitChild? row27970Orientation.signs box27970_14_gram34_run32 0 0 1 11 (61117614346786) true = box27970_14_gram34_right := by decide +kernel

private def box27970_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram34_left.bind (run row27970Orientation.signs 32 0x90a4a062a2b1b26194b0ba902190ba40923060a992a6a1b496b39083a05360b2a062a2b1b2615341ba903250ba4060b943b863b4a1b461b480b360b264b143b150b140b1b261b451b031ba90))).map Grid.toRows)
private def box27970_14_gram35_run0 : Option (Grid 12) := box27970_14_gram35_run0Rows.map Grid.ofRows
private theorem box27970_14_gram35_run0_eq : (box27970_14_gram34_left.bind (run row27970Orientation.signs 32 0x90a4a062a2b1b26194b0ba902190ba40923060a992a6a1b496b39083a05360b2a062a2b1b2615341ba903250ba4060b943b863b4a1b461b480b360b264b143b150b140b1b261b451b031ba90)) = box27970_14_gram35_run0 := by decide +kernel

private def box27970_14_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram35_run0.bind (run row27970Orientation.signs 6 0x90a4a062a2b1b26194b0ba90))).map Grid.toRows)
private def box27970_14_gram35_run32 : Option (Grid 12) := box27970_14_gram35_run32Rows.map Grid.ofRows
private theorem box27970_14_gram35_run32_eq : (box27970_14_gram35_run0.bind (run row27970Orientation.signs 6 0x90a4a062a2b1b26194b0ba90)) = box27970_14_gram35_run32 := by decide +kernel

private theorem box27970_14_gram35_run : box27970_14_gram34_left.bind (run row27970Orientation.signs 38 0x90a4a062a2b1b26194b0ba902190ba40923060a992a6a1b496b39083a05360b2a062a2b1b2615341ba903250ba4060b943b863b4a1b461b480b360b264b143b150b140b1b261b451b031ba90) = box27970_14_gram35_run32 :=
  run_from_eq row27970Orientation.signs 32 6 0x90a4a062a2b1b26194b0ba902190ba40923060a992a6a1b496b39083a05360b2a062a2b1b2615341ba903250ba4060b943b863b4a1b461b480b360b264b143b150b140b1b261b451b031ba90 box27970_14_gram35_run0_eq (box27970_14_gram35_run32_eq)

def box27970_14_gram35 : Tree 12 := .close 38 0x90a4a062a2b1b26194b0ba902190ba40923060a992a6a1b496b39083a05360b2a062a2b1b2615341ba903250ba4060b943b863b4a1b461b480b360b264b143b150b140b1b261b451b031ba90
private theorem box27970_14_gram35_checked : box27970_14_gram35.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box27970_14_gram35_run (by decide +kernel)

private def box27970_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram34_right.bind (run row27970Orientation.signs 16 0x90a49083a062a2b1b26194b0ba9060b9a1b461b380b360b240b1b451b031ba90))).map Grid.toRows)
private def box27970_14_gram36_run0 : Option (Grid 12) := box27970_14_gram36_run0Rows.map Grid.ofRows
private theorem box27970_14_gram36_run0_eq : (box27970_14_gram34_right.bind (run row27970Orientation.signs 16 0x90a49083a062a2b1b26194b0ba9060b9a1b461b380b360b240b1b451b031ba90)) = box27970_14_gram36_run0 := by decide +kernel

private theorem box27970_14_gram36_run : box27970_14_gram34_right.bind (run row27970Orientation.signs 16 0x90a49083a062a2b1b26194b0ba9060b9a1b461b380b360b240b1b451b031ba90) = box27970_14_gram36_run0 :=
  box27970_14_gram36_run0_eq

def box27970_14_gram36 : Tree 12 := .close 16 0x90a49083a062a2b1b26194b0ba9060b9a1b461b380b360b240b1b451b031ba90
private theorem box27970_14_gram36_checked : box27970_14_gram36.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box27970_14_gram36_run (by decide +kernel)

def box27970_14_gram34 : Tree 12 := .split 49 0xa3b9a062ba63a253a05360b2b2612130a3b961b4ba935273ba6364b13250a3b960b973b8528752b6a186a89575b496b365b361b3b0839083ba6350b1b781827163b9a39580b385938193a0939683b08390838091534143b863b498b391b343b1b031 1 11 (61117614346786) box27970_14_gram35 box27970_14_gram36
private theorem box27970_14_gram34_checked : box27970_14_gram34.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram33_left = true :=
  Tree.checkToFrom_split_eq box27970_14_gram34_run box27970_14_gram34_left_eq box27970_14_gram34_right_eq box27970_14_gram35_checked box27970_14_gram36_checked

private def box27970_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram33_right.bind (run row27970Orientation.signs 12 0x61b3a093b0839083809163b9968343b863b498b391b343b1))).map Grid.toRows)
private def box27970_14_gram37_run0 : Option (Grid 12) := box27970_14_gram37_run0Rows.map Grid.ofRows
private theorem box27970_14_gram37_run0_eq : (box27970_14_gram33_right.bind (run row27970Orientation.signs 12 0x61b3a093b0839083809163b9968343b863b498b391b343b1)) = box27970_14_gram37_run0 := by decide +kernel

private theorem box27970_14_gram37_run : box27970_14_gram33_right.bind (run row27970Orientation.signs 12 0x61b3a093b0839083809163b9968343b863b498b391b343b1) = box27970_14_gram37_run0 :=
  box27970_14_gram37_run0_eq

private def box27970_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram37_run0 0 0 1 11 (61117614346786) false).map Grid.toRows)
private def box27970_14_gram37_left : Option (Grid 12) := box27970_14_gram37_leftRows.map Grid.ofRows
private theorem box27970_14_gram37_left_eq : splitChild? row27970Orientation.signs box27970_14_gram37_run0 0 0 1 11 (61117614346786) false = box27970_14_gram37_left := by decide +kernel

private def box27970_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram37_run0 0 0 1 11 (61117614346786) true).map Grid.toRows)
private def box27970_14_gram37_right : Option (Grid 12) := box27970_14_gram37_rightRows.map Grid.ofRows
private theorem box27970_14_gram37_right_eq : splitChild? row27970Orientation.signs box27970_14_gram37_run0 0 0 1 11 (61117614346786) true = box27970_14_gram37_right := by decide +kernel

private def box27970_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram37_left.bind (run row27970Orientation.signs 32 0xb39494a09083a062a281827194b021b060b9a895a09571b480b4a19495b3859396839083a86360b285b184b153b180b1b781b261534194b091b021b085b463b461b4b27481b3908384b164b143b142b180b150b140b1b451b031))).map Grid.toRows)
private def box27970_14_gram38_run0 : Option (Grid 12) := box27970_14_gram38_run0Rows.map Grid.ofRows
private theorem box27970_14_gram38_run0_eq : (box27970_14_gram37_left.bind (run row27970Orientation.signs 32 0xb39494a09083a062a281827194b021b060b9a895a09571b480b4a19495b3859396839083a86360b285b184b153b180b1b781b261534194b091b021b085b463b461b4b27481b3908384b164b143b142b180b150b140b1b451b031)) = box27970_14_gram38_run0 := by decide +kernel

private def box27970_14_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram38_run0.bind (run row27970Orientation.signs 13 0xb39494a09083a062a281827194b021b060b9a895a09571b480b4))).map Grid.toRows)
private def box27970_14_gram38_run32 : Option (Grid 12) := box27970_14_gram38_run32Rows.map Grid.ofRows
private theorem box27970_14_gram38_run32_eq : (box27970_14_gram38_run0.bind (run row27970Orientation.signs 13 0xb39494a09083a062a281827194b021b060b9a895a09571b480b4)) = box27970_14_gram38_run32 := by decide +kernel

private theorem box27970_14_gram38_run : box27970_14_gram37_left.bind (run row27970Orientation.signs 45 0xb39494a09083a062a281827194b021b060b9a895a09571b480b4a19495b3859396839083a86360b285b184b153b180b1b781b261534194b091b021b085b463b461b4b27481b3908384b164b143b142b180b150b140b1b451b031) = box27970_14_gram38_run32 :=
  run_from_eq row27970Orientation.signs 32 13 0xb39494a09083a062a281827194b021b060b9a895a09571b480b4a19495b3859396839083a86360b285b184b153b180b1b781b261534194b091b021b085b463b461b4b27481b3908384b164b143b142b180b150b140b1b451b031 box27970_14_gram38_run0_eq (box27970_14_gram38_run32_eq)

def box27970_14_gram38 : Tree 12 := .close 45 0xb39494a09083a062a281827194b021b060b9a895a09571b480b4a19495b3859396839083a86360b285b184b153b180b1b781b261534194b091b021b085b463b461b4b27481b3908384b164b143b142b180b150b140b1b451b031
private theorem box27970_14_gram38_checked : box27970_14_gram38.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram37_left = true :=
  Tree.checkToFrom_close_eq box27970_14_gram38_run (by decide +kernel)

private def box27970_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram37_right.bind (run row27970Orientation.signs 32 0x90a4a062a2b0ba90a062b26121b061b4a25360b264b1b26194b021b0325060b952b6a09565b361b390835273325063b973b85287a39580b495b39683a05350b140b1b781b2615341b03175b463b471b461b481b361b3b04384b164b143b152b1b781b451))).map Grid.toRows)
private def box27970_14_gram39_run0 : Option (Grid 12) := box27970_14_gram39_run0Rows.map Grid.ofRows
private theorem box27970_14_gram39_run0_eq : (box27970_14_gram37_right.bind (run row27970Orientation.signs 32 0x90a4a062a2b0ba90a062b26121b061b4a25360b264b1b26194b021b0325060b952b6a09565b361b390835273325063b973b85287a39580b495b39683a05350b140b1b781b2615341b03175b463b471b461b481b361b3b04384b164b143b152b1b781b451)) = box27970_14_gram39_run0 := by decide +kernel

private def box27970_14_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram39_run0.bind (run row27970Orientation.signs 18 0x90a4a062a2b0ba90a062b26121b061b4a25360b264b1b26194b021b0325060b952b6a095))).map Grid.toRows)
private def box27970_14_gram39_run32 : Option (Grid 12) := box27970_14_gram39_run32Rows.map Grid.ofRows
private theorem box27970_14_gram39_run32_eq : (box27970_14_gram39_run0.bind (run row27970Orientation.signs 18 0x90a4a062a2b0ba90a062b26121b061b4a25360b264b1b26194b021b0325060b952b6a095)) = box27970_14_gram39_run32 := by decide +kernel

private theorem box27970_14_gram39_run : box27970_14_gram37_right.bind (run row27970Orientation.signs 50 0x90a4a062a2b0ba90a062b26121b061b4a25360b264b1b26194b021b0325060b952b6a09565b361b390835273325063b973b85287a39580b495b39683a05350b140b1b781b2615341b03175b463b471b461b481b361b3b04384b164b143b152b1b781b451) = box27970_14_gram39_run32 :=
  run_from_eq row27970Orientation.signs 32 18 0x90a4a062a2b0ba90a062b26121b061b4a25360b264b1b26194b021b0325060b952b6a09565b361b390835273325063b973b85287a39580b495b39683a05350b140b1b781b2615341b03175b463b471b461b481b361b3b04384b164b143b152b1b781b451 box27970_14_gram39_run0_eq (box27970_14_gram39_run32_eq)

def box27970_14_gram39 : Tree 12 := .close 50 0x90a4a062a2b0ba90a062b26121b061b4a25360b264b1b26194b021b0325060b952b6a09565b361b390835273325063b973b85287a39580b495b39683a05350b140b1b781b2615341b03175b463b471b461b481b361b3b04384b164b143b152b1b781b451
private theorem box27970_14_gram39_checked : box27970_14_gram39.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram37_right = true :=
  Tree.checkToFrom_close_eq box27970_14_gram39_run (by decide +kernel)

def box27970_14_gram37 : Tree 12 := .split 12 0x61b3a093b0839083809163b9968343b863b498b391b343b1 1 11 (61117614346786) box27970_14_gram38 box27970_14_gram39
private theorem box27970_14_gram37_checked : box27970_14_gram37.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram33_right = true :=
  Tree.checkToFrom_split_eq box27970_14_gram37_run box27970_14_gram37_left_eq box27970_14_gram37_right_eq box27970_14_gram38_checked box27970_14_gram39_checked

def box27970_14_gram33 : Tree 12 := .split 2 0xa893b451 3 11 (-129883336254858) box27970_14_gram34 box27970_14_gram37
private theorem box27970_14_gram33_checked : box27970_14_gram33.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram32_left = true :=
  Tree.checkToFrom_split_eq box27970_14_gram33_run box27970_14_gram33_left_eq box27970_14_gram33_right_eq box27970_14_gram34_checked box27970_14_gram37_checked

private def box27970_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram32_right.bind (run row27970Orientation.signs 24 0x61b480b45341403163b99683b08380b498b3a093b08390835273b34173b843b875b463b480b484b143b1b781b451b031))).map Grid.toRows)
private def box27970_14_gram40_run0 : Option (Grid 12) := box27970_14_gram40_run0Rows.map Grid.ofRows
private theorem box27970_14_gram40_run0_eq : (box27970_14_gram32_right.bind (run row27970Orientation.signs 24 0x61b480b45341403163b99683b08380b498b3a093b08390835273b34173b843b875b463b480b484b143b1b781b451b031)) = box27970_14_gram40_run0 := by decide +kernel

private theorem box27970_14_gram40_run : box27970_14_gram32_right.bind (run row27970Orientation.signs 24 0x61b480b45341403163b99683b08380b498b3a093b08390835273b34173b843b875b463b480b484b143b1b781b451b031) = box27970_14_gram40_run0 :=
  box27970_14_gram40_run0_eq

private def box27970_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram40_run0 0 0 3 11 (-128563236705209) false).map Grid.toRows)
private def box27970_14_gram40_left : Option (Grid 12) := box27970_14_gram40_leftRows.map Grid.ofRows
private theorem box27970_14_gram40_left_eq : splitChild? row27970Orientation.signs box27970_14_gram40_run0 0 0 3 11 (-128563236705209) false = box27970_14_gram40_left := by decide +kernel

private def box27970_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram40_run0 0 0 3 11 (-128563236705209) true).map Grid.toRows)
private def box27970_14_gram40_right : Option (Grid 12) := box27970_14_gram40_rightRows.map Grid.ofRows
private theorem box27970_14_gram40_right_eq : splitChild? row27970Orientation.signs box27970_14_gram40_run0 0 0 3 11 (-128563236705209) true = box27970_14_gram40_right := by decide +kernel

private def box27970_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram40_left.bind (run row27970Orientation.signs 31 0x312032b921b692a696b392b361b3b263a253b261534192503250923021303210a3b963b952b621b663b465b361b396839083ba6363b143b180b150b1b031))).map Grid.toRows)
private def box27970_14_gram41_run0 : Option (Grid 12) := box27970_14_gram41_run0Rows.map Grid.ofRows
private theorem box27970_14_gram41_run0_eq : (box27970_14_gram40_left.bind (run row27970Orientation.signs 31 0x312032b921b692a696b392b361b3b263a253b261534192503250923021303210a3b963b952b621b663b465b361b396839083ba6363b143b180b150b1b031)) = box27970_14_gram41_run0 := by decide +kernel

private theorem box27970_14_gram41_run : box27970_14_gram40_left.bind (run row27970Orientation.signs 31 0x312032b921b692a696b392b361b3b263a253b261534192503250923021303210a3b963b952b621b663b465b361b396839083ba6363b143b180b150b1b031) = box27970_14_gram41_run0 :=
  box27970_14_gram41_run0_eq

def box27970_14_gram41 : Tree 12 := .close 31 0x312032b921b692a696b392b361b3b263a253b261534192503250923021303210a3b963b952b621b663b465b361b396839083ba6363b143b180b150b1b031
private theorem box27970_14_gram41_checked : box27970_14_gram41.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram40_left = true :=
  Tree.checkToFrom_close_eq box27970_14_gram41_run (by decide +kernel)

private def box27970_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram40_right.bind (run row27970Orientation.signs 32 0xa062a253527360b28271b2619230213073b875b4b781325060b952b671b461b496b365b363b9a39595b361b3ba9385938193968391839083a05364b150b1534163b943b8a39598b391b361b380b3b083))).map Grid.toRows)
private def box27970_14_gram42_run0 : Option (Grid 12) := box27970_14_gram42_run0Rows.map Grid.ofRows
private theorem box27970_14_gram42_run0_eq : (box27970_14_gram40_right.bind (run row27970Orientation.signs 32 0xa062a253527360b28271b2619230213073b875b4b781325060b952b671b461b496b365b363b9a39595b361b3ba9385938193968391839083a05364b150b1534163b943b8a39598b391b361b380b3b083)) = box27970_14_gram42_run0 := by decide +kernel

private def box27970_14_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram42_run0.bind (run row27970Orientation.signs 8 0xa062a253527360b28271b26192302130))).map Grid.toRows)
private def box27970_14_gram42_run32 : Option (Grid 12) := box27970_14_gram42_run32Rows.map Grid.ofRows
private theorem box27970_14_gram42_run32_eq : (box27970_14_gram42_run0.bind (run row27970Orientation.signs 8 0xa062a253527360b28271b26192302130)) = box27970_14_gram42_run32 := by decide +kernel

private theorem box27970_14_gram42_run : box27970_14_gram40_right.bind (run row27970Orientation.signs 40 0xa062a253527360b28271b2619230213073b875b4b781325060b952b671b461b496b365b363b9a39595b361b3ba9385938193968391839083a05364b150b1534163b943b8a39598b391b361b380b3b083) = box27970_14_gram42_run32 :=
  run_from_eq row27970Orientation.signs 32 8 0xa062a253527360b28271b2619230213073b875b4b781325060b952b671b461b496b365b363b9a39595b361b3ba9385938193968391839083a05364b150b1534163b943b8a39598b391b361b380b3b083 box27970_14_gram42_run0_eq (box27970_14_gram42_run32_eq)

private def box27970_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram42_run32 0 0 1 11 (74053315182017) false).map Grid.toRows)
private def box27970_14_gram42_left : Option (Grid 12) := box27970_14_gram42_leftRows.map Grid.ofRows
private theorem box27970_14_gram42_left_eq : splitChild? row27970Orientation.signs box27970_14_gram42_run32 0 0 1 11 (74053315182017) false = box27970_14_gram42_left := by decide +kernel

private def box27970_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_14_gram42_run32 0 0 1 11 (74053315182017) true).map Grid.toRows)
private def box27970_14_gram42_right : Option (Grid 12) := box27970_14_gram42_rightRows.map Grid.ofRows
private theorem box27970_14_gram42_right_eq : splitChild? row27970Orientation.signs box27970_14_gram42_run32 0 0 1 11 (74053315182017) true = box27970_14_gram42_right := by decide +kernel

private def box27970_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram42_left.bind (run row27970Orientation.signs 32 0x90a4a062a2b1b261ba902190925060a992a6a1b4a194ba63a253925360b2a062b26194b0ba902190923092a6a395a09595b39083a25360b2a062b26153414031325060b943b8528775b461b480b360b243b150b1b261b451b031))).map Grid.toRows)
private def box27970_14_gram43_run0 : Option (Grid 12) := box27970_14_gram43_run0Rows.map Grid.ofRows
private theorem box27970_14_gram43_run0_eq : (box27970_14_gram42_left.bind (run row27970Orientation.signs 32 0x90a4a062a2b1b261ba902190925060a992a6a1b4a194ba63a253925360b2a062b26194b0ba902190923092a6a395a09595b39083a25360b2a062b26153414031325060b943b8528775b461b480b360b243b150b1b261b451b031)) = box27970_14_gram43_run0 := by decide +kernel

private def box27970_14_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram43_run0.bind (run row27970Orientation.signs 13 0x90a4a062a2b1b261ba902190925060a992a6a1b4a194ba63a253))).map Grid.toRows)
private def box27970_14_gram43_run32 : Option (Grid 12) := box27970_14_gram43_run32Rows.map Grid.ofRows
private theorem box27970_14_gram43_run32_eq : (box27970_14_gram43_run0.bind (run row27970Orientation.signs 13 0x90a4a062a2b1b261ba902190925060a992a6a1b4a194ba63a253)) = box27970_14_gram43_run32 := by decide +kernel

private theorem box27970_14_gram43_run : box27970_14_gram42_left.bind (run row27970Orientation.signs 45 0x90a4a062a2b1b261ba902190925060a992a6a1b4a194ba63a253925360b2a062b26194b0ba902190923092a6a395a09595b39083a25360b2a062b26153414031325060b943b8528775b461b480b360b243b150b1b261b451b031) = box27970_14_gram43_run32 :=
  run_from_eq row27970Orientation.signs 32 13 0x90a4a062a2b1b261ba902190925060a992a6a1b4a194ba63a253925360b2a062b26194b0ba902190923092a6a395a09595b39083a25360b2a062b26153414031325060b943b8528775b461b480b360b243b150b1b261b451b031 box27970_14_gram43_run0_eq (box27970_14_gram43_run32_eq)

def box27970_14_gram43 : Tree 12 := .close 45 0x90a4a062a2b1b261ba902190925060a992a6a1b4a194ba63a253925360b2a062b26194b0ba902190923092a6a395a09595b39083a25360b2a062b26153414031325060b943b8528775b461b480b360b243b150b1b261b451b031
private theorem box27970_14_gram43_checked : box27970_14_gram43.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram42_left = true :=
  Tree.checkToFrom_close_eq box27970_14_gram43_run (by decide +kernel)

private def box27970_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram42_right.bind (run row27970Orientation.signs 32 0xa0949083a0628032a2b132b1b2a1a2918291827194b094a0ba90ba40213032b960b992a6a1b4a19496b392b3819391839083b263a253925360b2a062b261b041403194b021b0ba90325060b943b8528775b463b481b461b4ba5464b391b361b380b3846360b243b150b140b1b261b451b031))).map Grid.toRows)
private def box27970_14_gram44_run0 : Option (Grid 12) := box27970_14_gram44_run0Rows.map Grid.ofRows
private theorem box27970_14_gram44_run0_eq : (box27970_14_gram42_right.bind (run row27970Orientation.signs 32 0xa0949083a0628032a2b132b1b2a1a2918291827194b094a0ba90ba40213032b960b992a6a1b4a19496b392b3819391839083b263a253925360b2a062b261b041403194b021b0ba90325060b943b8528775b463b481b461b4ba5464b391b361b380b3846360b243b150b140b1b261b451b031)) = box27970_14_gram44_run0 := by decide +kernel

private def box27970_14_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_14_gram44_run0.bind (run row27970Orientation.signs 25 0xa0949083a0628032a2b132b1b2a1a2918291827194b094a0ba90ba40213032b960b992a6a1b4a19496b392b3819391839083))).map Grid.toRows)
private def box27970_14_gram44_run32 : Option (Grid 12) := box27970_14_gram44_run32Rows.map Grid.ofRows
private theorem box27970_14_gram44_run32_eq : (box27970_14_gram44_run0.bind (run row27970Orientation.signs 25 0xa0949083a0628032a2b132b1b2a1a2918291827194b094a0ba90ba40213032b960b992a6a1b4a19496b392b3819391839083)) = box27970_14_gram44_run32 := by decide +kernel

private theorem box27970_14_gram44_run : box27970_14_gram42_right.bind (run row27970Orientation.signs 57 0xa0949083a0628032a2b132b1b2a1a2918291827194b094a0ba90ba40213032b960b992a6a1b4a19496b392b3819391839083b263a253925360b2a062b261b041403194b021b0ba90325060b943b8528775b463b481b461b4ba5464b391b361b380b3846360b243b150b140b1b261b451b031) = box27970_14_gram44_run32 :=
  run_from_eq row27970Orientation.signs 32 25 0xa0949083a0628032a2b132b1b2a1a2918291827194b094a0ba90ba40213032b960b992a6a1b4a19496b392b3819391839083b263a253925360b2a062b261b041403194b021b0ba90325060b943b8528775b463b481b461b4ba5464b391b361b380b3846360b243b150b140b1b261b451b031 box27970_14_gram44_run0_eq (box27970_14_gram44_run32_eq)

def box27970_14_gram44 : Tree 12 := .close 57 0xa0949083a0628032a2b132b1b2a1a2918291827194b094a0ba90ba40213032b960b992a6a1b4a19496b392b3819391839083b263a253925360b2a062b261b041403194b021b0ba90325060b943b8528775b463b481b461b4ba5464b391b361b380b3846360b243b150b140b1b261b451b031
private theorem box27970_14_gram44_checked : box27970_14_gram44.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram42_right = true :=
  Tree.checkToFrom_close_eq box27970_14_gram44_run (by decide +kernel)

def box27970_14_gram42 : Tree 12 := .split 40 0xa062a253527360b28271b2619230213073b875b4b781325060b952b671b461b496b365b363b9a39595b361b3ba9385938193968391839083a05364b150b1534163b943b8a39598b391b361b380b3b083 1 11 (74053315182017) box27970_14_gram43 box27970_14_gram44
private theorem box27970_14_gram42_checked : box27970_14_gram42.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram40_right = true :=
  Tree.checkToFrom_split_eq box27970_14_gram42_run box27970_14_gram42_left_eq box27970_14_gram42_right_eq box27970_14_gram43_checked box27970_14_gram44_checked

def box27970_14_gram40 : Tree 12 := .split 24 0x61b480b45341403163b99683b08380b498b3a093b08390835273b34173b843b875b463b480b484b143b1b781b451b031 3 11 (-128563236705209) box27970_14_gram41 box27970_14_gram42
private theorem box27970_14_gram40_checked : box27970_14_gram40.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram32_right = true :=
  Tree.checkToFrom_split_eq box27970_14_gram40_run box27970_14_gram40_left_eq box27970_14_gram40_right_eq box27970_14_gram41_checked box27970_14_gram42_checked

def box27970_14_gram32 : Tree 12 := .split 1 0x98b3 1 11 (67585464764402) box27970_14_gram33 box27970_14_gram40
private theorem box27970_14_gram32_checked : box27970_14_gram32.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram30_right = true :=
  Tree.checkToFrom_split_eq box27970_14_gram32_run box27970_14_gram32_left_eq box27970_14_gram32_right_eq box27970_14_gram33_checked box27970_14_gram40_checked

def box27970_14_gram30 : Tree 12 := .split 4 0x63b975b4b781b451 3 11 (-140712780509107) box27970_14_gram31 box27970_14_gram32
theorem box27970_14_gram30_checked : box27970_14_gram30.checkToFrom row27970Orientation.signs (fun _ => false) box27970_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box27970_14_gram30_run box27970_14_gram30_left_eq box27970_14_gram30_right_eq box27970_14_gram31_checked box27970_14_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
