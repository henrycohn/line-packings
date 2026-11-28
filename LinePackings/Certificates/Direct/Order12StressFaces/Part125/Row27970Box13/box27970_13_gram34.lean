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
private def box27970_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram10_right.bind (run row27970Orientation.signs 5 0x63b975b484b1b781b451))).map Grid.toRows)
private def box27970_13_gram34_run0 : Option (Grid 12) := box27970_13_gram34_run0Rows.map Grid.ofRows
private theorem box27970_13_gram34_run0_eq : (box27970_13_gram10_right.bind (run row27970Orientation.signs 5 0x63b975b484b1b781b451)) = box27970_13_gram34_run0 := by decide +kernel

private theorem box27970_13_gram34_run : box27970_13_gram10_right.bind (run row27970Orientation.signs 5 0x63b975b484b1b781b451) = box27970_13_gram34_run0 :=
  box27970_13_gram34_run0_eq

private def box27970_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram34_run0 0 0 3 11 (-140730532128436) false).map Grid.toRows)
private def box27970_13_gram34_left : Option (Grid 12) := box27970_13_gram34_leftRows.map Grid.ofRows
private theorem box27970_13_gram34_left_eq : splitChild? row27970Orientation.signs box27970_13_gram34_run0 0 0 3 11 (-140730532128436) false = box27970_13_gram34_left := by decide +kernel

private def box27970_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram34_run0 0 0 3 11 (-140730532128436) true).map Grid.toRows)
private def box27970_13_gram34_right : Option (Grid 12) := box27970_13_gram34_rightRows.map Grid.ofRows
private theorem box27970_13_gram34_right_eq : splitChild? row27970Orientation.signs box27970_13_gram34_run0 0 0 3 11 (-140730532128436) true = box27970_13_gram34_right := by decide +kernel

private def box27970_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram34_left.bind (run row27970Orientation.signs 32 0x40a990a4a06294b060a99083a253a053a062803140313250a3b960b952b696b365b38193b08390835273ba63a25360b23250a3b963b973b852b675b498b396b365b391b39683b2735273ba6350b18091b781b341534163b9a39598b391b38193a09396839183b08343b18091b341534163b973b843b896a563b498b365b391b353b143b1b031))).map Grid.toRows)
private def box27970_13_gram35_run0 : Option (Grid 12) := box27970_13_gram35_run0Rows.map Grid.ofRows
private theorem box27970_13_gram35_run0_eq : (box27970_13_gram34_left.bind (run row27970Orientation.signs 32 0x40a990a4a06294b060a99083a253a053a062803140313250a3b960b952b696b365b38193b08390835273ba63a25360b23250a3b963b973b852b675b498b396b365b391b39683b2735273ba6350b18091b781b341534163b9a39598b391b38193a09396839183b08343b18091b341534163b973b843b896a563b498b365b391b353b143b1b031)) = box27970_13_gram35_run0 := by decide +kernel

private def box27970_13_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram35_run0.bind (run row27970Orientation.signs 32 0x40a990a4a06294b060a99083a253a053a062803140313250a3b960b952b696b365b38193b08390835273ba63a25360b23250a3b963b973b852b675b498b396b365b391b39683))).map Grid.toRows)
private def box27970_13_gram35_run32 : Option (Grid 12) := box27970_13_gram35_run32Rows.map Grid.ofRows
private theorem box27970_13_gram35_run32_eq : (box27970_13_gram35_run0.bind (run row27970Orientation.signs 32 0x40a990a4a06294b060a99083a253a053a062803140313250a3b960b952b696b365b38193b08390835273ba63a25360b23250a3b963b973b852b675b498b396b365b391b39683)) = box27970_13_gram35_run32 := by decide +kernel

private def box27970_13_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram35_run32.bind (run row27970Orientation.signs 3 0x40a990a4a062))).map Grid.toRows)
private def box27970_13_gram35_run64 : Option (Grid 12) := box27970_13_gram35_run64Rows.map Grid.ofRows
private theorem box27970_13_gram35_run64_eq : (box27970_13_gram35_run32.bind (run row27970Orientation.signs 3 0x40a990a4a062)) = box27970_13_gram35_run64 := by decide +kernel

private theorem box27970_13_gram35_run : box27970_13_gram34_left.bind (run row27970Orientation.signs 67 0x40a990a4a06294b060a99083a253a053a062803140313250a3b960b952b696b365b38193b08390835273ba63a25360b23250a3b963b973b852b675b498b396b365b391b39683b2735273ba6350b18091b781b341534163b9a39598b391b38193a09396839183b08343b18091b341534163b973b843b896a563b498b365b391b353b143b1b031) = box27970_13_gram35_run64 :=
  run_from_eq row27970Orientation.signs 32 35 0x40a990a4a06294b060a99083a253a053a062803140313250a3b960b952b696b365b38193b08390835273ba63a25360b23250a3b963b973b852b675b498b396b365b391b39683b2735273ba6350b18091b781b341534163b9a39598b391b38193a09396839183b08343b18091b341534163b973b843b896a563b498b365b391b353b143b1b031 box27970_13_gram35_run0_eq (run_from_eq row27970Orientation.signs 32 3 0x40a990a4a06294b060a99083a253a053a062803140313250a3b960b952b696b365b38193b08390835273ba63a25360b23250a3b963b973b852b675b498b396b365b391b39683 box27970_13_gram35_run32_eq (box27970_13_gram35_run64_eq))

def box27970_13_gram35 : Tree 12 := .close 67 0x40a990a4a06294b060a99083a253a053a062803140313250a3b960b952b696b365b38193b08390835273ba63a25360b23250a3b963b973b852b675b498b396b365b391b39683b2735273ba6350b18091b781b341534163b9a39598b391b38193a09396839183b08343b18091b341534163b973b843b896a563b498b365b391b353b143b1b031
private theorem box27970_13_gram35_checked : box27970_13_gram35.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram34_left = true :=
  Tree.checkToFrom_close_eq box27970_13_gram35_run (by decide +kernel)

private def box27970_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram34_right.bind (run row27970Orientation.signs 2 0x918398b3))).map Grid.toRows)
private def box27970_13_gram36_run0 : Option (Grid 12) := box27970_13_gram36_run0Rows.map Grid.ofRows
private theorem box27970_13_gram36_run0_eq : (box27970_13_gram34_right.bind (run row27970Orientation.signs 2 0x918398b3)) = box27970_13_gram36_run0 := by decide +kernel

private theorem box27970_13_gram36_run : box27970_13_gram34_right.bind (run row27970Orientation.signs 2 0x918398b3) = box27970_13_gram36_run0 :=
  box27970_13_gram36_run0_eq

private def box27970_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram36_run0 0 0 1 11 (67414390130031) false).map Grid.toRows)
private def box27970_13_gram36_left : Option (Grid 12) := box27970_13_gram36_leftRows.map Grid.ofRows
private theorem box27970_13_gram36_left_eq : splitChild? row27970Orientation.signs box27970_13_gram36_run0 0 0 1 11 (67414390130031) false = box27970_13_gram36_left := by decide +kernel

private def box27970_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram36_run0 0 0 1 11 (67414390130031) true).map Grid.toRows)
private def box27970_13_gram36_right : Option (Grid 12) := box27970_13_gram36_rightRows.map Grid.ofRows
private theorem box27970_13_gram36_right_eq : splitChild? row27970Orientation.signs box27970_13_gram36_run0 0 0 1 11 (67414390130031) true = box27970_13_gram36_right := by decide +kernel

private def box27970_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram36_left.bind (run row27970Orientation.signs 1 0xb451))).map Grid.toRows)
private def box27970_13_gram37_run0 : Option (Grid 12) := box27970_13_gram37_run0Rows.map Grid.ofRows
private theorem box27970_13_gram37_run0_eq : (box27970_13_gram36_left.bind (run row27970Orientation.signs 1 0xb451)) = box27970_13_gram37_run0 := by decide +kernel

private theorem box27970_13_gram37_run : box27970_13_gram36_left.bind (run row27970Orientation.signs 1 0xb451) = box27970_13_gram37_run0 :=
  box27970_13_gram37_run0_eq

private def box27970_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram37_run0 0 0 3 11 (-129525835548694) false).map Grid.toRows)
private def box27970_13_gram37_left : Option (Grid 12) := box27970_13_gram37_leftRows.map Grid.ofRows
private theorem box27970_13_gram37_left_eq : splitChild? row27970Orientation.signs box27970_13_gram37_run0 0 0 3 11 (-129525835548694) false = box27970_13_gram37_left := by decide +kernel

private def box27970_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram37_run0 0 0 3 11 (-129525835548694) true).map Grid.toRows)
private def box27970_13_gram37_right : Option (Grid 12) := box27970_13_gram37_rightRows.map Grid.ofRows
private theorem box27970_13_gram37_right_eq : splitChild? row27970Orientation.signs box27970_13_gram37_run0 0 0 3 11 (-129525835548694) true = box27970_13_gram37_right := by decide +kernel

private def box27970_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram37_left.bind (run row27970Orientation.signs 32 0xa3b9ba632130a3b95273ba633250a3b961b4ba935273ba6364b150b1a3b973b852b675b496b365b361b3b0839083ba63b781827163b980b385938193a0939683b0838091534143b863b498b391b343b1b031))).map Grid.toRows)
private def box27970_13_gram38_run0 : Option (Grid 12) := box27970_13_gram38_run0Rows.map Grid.ofRows
private theorem box27970_13_gram38_run0_eq : (box27970_13_gram37_left.bind (run row27970Orientation.signs 32 0xa3b9ba632130a3b95273ba633250a3b961b4ba935273ba6364b150b1a3b973b852b675b496b365b361b3b0839083ba63b781827163b980b385938193a0939683b0838091534143b863b498b391b343b1b031)) = box27970_13_gram38_run0 := by decide +kernel

private def box27970_13_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram38_run0.bind (run row27970Orientation.signs 9 0xa3b9ba632130a3b95273ba633250a3b961b4))).map Grid.toRows)
private def box27970_13_gram38_run32 : Option (Grid 12) := box27970_13_gram38_run32Rows.map Grid.ofRows
private theorem box27970_13_gram38_run32_eq : (box27970_13_gram38_run0.bind (run row27970Orientation.signs 9 0xa3b9ba632130a3b95273ba633250a3b961b4)) = box27970_13_gram38_run32 := by decide +kernel

private theorem box27970_13_gram38_run : box27970_13_gram37_left.bind (run row27970Orientation.signs 41 0xa3b9ba632130a3b95273ba633250a3b961b4ba935273ba6364b150b1a3b973b852b675b496b365b361b3b0839083ba63b781827163b980b385938193a0939683b0838091534143b863b498b391b343b1b031) = box27970_13_gram38_run32 :=
  run_from_eq row27970Orientation.signs 32 9 0xa3b9ba632130a3b95273ba633250a3b961b4ba935273ba6364b150b1a3b973b852b675b496b365b361b3b0839083ba63b781827163b980b385938193a0939683b0838091534143b863b498b391b343b1b031 box27970_13_gram38_run0_eq (box27970_13_gram38_run32_eq)

private def box27970_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram38_run32 0 0 1 11 (60792373792080) false).map Grid.toRows)
private def box27970_13_gram38_left : Option (Grid 12) := box27970_13_gram38_leftRows.map Grid.ofRows
private theorem box27970_13_gram38_left_eq : splitChild? row27970Orientation.signs box27970_13_gram38_run32 0 0 1 11 (60792373792080) false = box27970_13_gram38_left := by decide +kernel

private def box27970_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram38_run32 0 0 1 11 (60792373792080) true).map Grid.toRows)
private def box27970_13_gram38_right : Option (Grid 12) := box27970_13_gram38_rightRows.map Grid.ofRows
private theorem box27970_13_gram38_right_eq : splitChild? row27970Orientation.signs box27970_13_gram38_run32 0 0 1 11 (60792373792080) true = box27970_13_gram38_right := by decide +kernel

private def box27970_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram38_left.bind (run row27970Orientation.signs 32 0xa130a310a3b9a1b4a094a062a2b1b26194a0ba902190ba4060a992a6a1b4a194a25360b2a062b26194b0ba9032509230213060b952b696b365b390835273a253a05360b2a062b2615341325060b973b843b8528775b463b461b480b3a25360b284b164b143b150b140b1b781b261b451b031))).map Grid.toRows)
private def box27970_13_gram39_run0 : Option (Grid 12) := box27970_13_gram39_run0Rows.map Grid.ofRows
private theorem box27970_13_gram39_run0_eq : (box27970_13_gram38_left.bind (run row27970Orientation.signs 32 0xa130a310a3b9a1b4a094a062a2b1b26194a0ba902190ba4060a992a6a1b4a194a25360b2a062b26194b0ba9032509230213060b952b696b365b390835273a253a05360b2a062b2615341325060b973b843b8528775b463b461b480b3a25360b284b164b143b150b140b1b781b261b451b031)) = box27970_13_gram39_run0 := by decide +kernel

private def box27970_13_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram39_run0.bind (run row27970Orientation.signs 25 0xa130a310a3b9a1b4a094a062a2b1b26194a0ba902190ba4060a992a6a1b4a194a25360b2a062b26194b0ba90325092302130))).map Grid.toRows)
private def box27970_13_gram39_run32 : Option (Grid 12) := box27970_13_gram39_run32Rows.map Grid.ofRows
private theorem box27970_13_gram39_run32_eq : (box27970_13_gram39_run0.bind (run row27970Orientation.signs 25 0xa130a310a3b9a1b4a094a062a2b1b26194a0ba902190ba4060a992a6a1b4a194a25360b2a062b26194b0ba90325092302130)) = box27970_13_gram39_run32 := by decide +kernel

private theorem box27970_13_gram39_run : box27970_13_gram38_left.bind (run row27970Orientation.signs 57 0xa130a310a3b9a1b4a094a062a2b1b26194a0ba902190ba4060a992a6a1b4a194a25360b2a062b26194b0ba9032509230213060b952b696b365b390835273a253a05360b2a062b2615341325060b973b843b8528775b463b461b480b3a25360b284b164b143b150b140b1b781b261b451b031) = box27970_13_gram39_run32 :=
  run_from_eq row27970Orientation.signs 32 25 0xa130a310a3b9a1b4a094a062a2b1b26194a0ba902190ba4060a992a6a1b4a194a25360b2a062b26194b0ba9032509230213060b952b696b365b390835273a253a05360b2a062b2615341325060b973b843b8528775b463b461b480b3a25360b284b164b143b150b140b1b781b261b451b031 box27970_13_gram39_run0_eq (box27970_13_gram39_run32_eq)

def box27970_13_gram39 : Tree 12 := .close 57 0xa130a310a3b9a1b4a094a062a2b1b26194a0ba902190ba4060a992a6a1b4a194a25360b2a062b26194b0ba9032509230213060b952b696b365b390835273a253a05360b2a062b2615341325060b973b843b8528775b463b461b480b3a25360b284b164b143b150b140b1b781b261b451b031
private theorem box27970_13_gram39_checked : box27970_13_gram39.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram38_left = true :=
  Tree.checkToFrom_close_eq box27970_13_gram39_run (by decide +kernel)

private def box27970_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram38_right.bind (run row27970Orientation.signs 16 0x90a4a0629083a25360b294b0325060b9528775b480b350b140b1b261b451b031))).map Grid.toRows)
private def box27970_13_gram40_run0 : Option (Grid 12) := box27970_13_gram40_run0Rows.map Grid.ofRows
private theorem box27970_13_gram40_run0_eq : (box27970_13_gram38_right.bind (run row27970Orientation.signs 16 0x90a4a0629083a25360b294b0325060b9528775b480b350b140b1b261b451b031)) = box27970_13_gram40_run0 := by decide +kernel

private theorem box27970_13_gram40_run : box27970_13_gram38_right.bind (run row27970Orientation.signs 16 0x90a4a0629083a25360b294b0325060b9528775b480b350b140b1b261b451b031) = box27970_13_gram40_run0 :=
  box27970_13_gram40_run0_eq

def box27970_13_gram40 : Tree 12 := .close 16 0x90a4a0629083a25360b294b0325060b9528775b480b350b140b1b261b451b031
private theorem box27970_13_gram40_checked : box27970_13_gram40.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram38_right = true :=
  Tree.checkToFrom_close_eq box27970_13_gram40_run (by decide +kernel)

def box27970_13_gram38 : Tree 12 := .split 41 0xa3b9ba632130a3b95273ba633250a3b961b4ba935273ba6364b150b1a3b973b852b675b496b365b361b3b0839083ba63b781827163b980b385938193a0939683b0838091534143b863b498b391b343b1b031 1 11 (60792373792080) box27970_13_gram39 box27970_13_gram40
private theorem box27970_13_gram38_checked : box27970_13_gram38.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram37_left = true :=
  Tree.checkToFrom_split_eq box27970_13_gram38_run box27970_13_gram38_left_eq box27970_13_gram38_right_eq box27970_13_gram39_checked box27970_13_gram40_checked

private def box27970_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram37_right.bind (run row27970Orientation.signs 11 0x61b3b083809163b9968343b863b498b391b381b343b1))).map Grid.toRows)
private def box27970_13_gram41_run0 : Option (Grid 12) := box27970_13_gram41_run0Rows.map Grid.ofRows
private theorem box27970_13_gram41_run0_eq : (box27970_13_gram37_right.bind (run row27970Orientation.signs 11 0x61b3b083809163b9968343b863b498b391b381b343b1)) = box27970_13_gram41_run0 := by decide +kernel

private theorem box27970_13_gram41_run : box27970_13_gram37_right.bind (run row27970Orientation.signs 11 0x61b3b083809163b9968343b863b498b391b381b343b1) = box27970_13_gram41_run0 :=
  box27970_13_gram41_run0_eq

private def box27970_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram41_run0 0 0 1 11 (60792373792080) false).map Grid.toRows)
private def box27970_13_gram41_left : Option (Grid 12) := box27970_13_gram41_leftRows.map Grid.ofRows
private theorem box27970_13_gram41_left_eq : splitChild? row27970Orientation.signs box27970_13_gram41_run0 0 0 1 11 (60792373792080) false = box27970_13_gram41_left := by decide +kernel

private def box27970_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram41_run0 0 0 1 11 (60792373792080) true).map Grid.toRows)
private def box27970_13_gram41_right : Option (Grid 12) := box27970_13_gram41_rightRows.map Grid.ofRows
private theorem box27970_13_gram41_right_eq : splitChild? row27970Orientation.signs box27970_13_gram41_run0 0 0 1 11 (60792373792080) true = box27970_13_gram41_right := by decide +kernel

private def box27970_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram41_left.bind (run row27970Orientation.signs 32 0x72b1b781b271b261b72161b021b0b2a671b4ba7461b38193a253607276b170b1a791b781978152b0327063b960b997b873b8a39571b470b4a19495b391b353b1b7819681b261534194b091b021b071b461b4b27481b3908364b143b152b142b180b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_13_gram42_run0 : Option (Grid 12) := box27970_13_gram42_run0Rows.map Grid.ofRows
private theorem box27970_13_gram42_run0_eq : (box27970_13_gram41_left.bind (run row27970Orientation.signs 32 0x72b1b781b271b261b72161b021b0b2a671b4ba7461b38193a253607276b170b1a791b781978152b0327063b960b997b873b8a39571b470b4a19495b391b353b1b7819681b261534194b091b021b071b461b4b27481b3908364b143b152b142b180b150b140b1b781b451b031)) = box27970_13_gram42_run0 := by decide +kernel

private def box27970_13_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram42_run0.bind (run row27970Orientation.signs 22 0x72b1b781b271b261b72161b021b0b2a671b4ba7461b38193a253607276b170b1a791b781978152b0327063b9))).map Grid.toRows)
private def box27970_13_gram42_run32 : Option (Grid 12) := box27970_13_gram42_run32Rows.map Grid.ofRows
private theorem box27970_13_gram42_run32_eq : (box27970_13_gram42_run0.bind (run row27970Orientation.signs 22 0x72b1b781b271b261b72161b021b0b2a671b4ba7461b38193a253607276b170b1a791b781978152b0327063b9)) = box27970_13_gram42_run32 := by decide +kernel

private theorem box27970_13_gram42_run : box27970_13_gram41_left.bind (run row27970Orientation.signs 54 0x72b1b781b271b261b72161b021b0b2a671b4ba7461b38193a253607276b170b1a791b781978152b0327063b960b997b873b8a39571b470b4a19495b391b353b1b7819681b261534194b091b021b071b461b4b27481b3908364b143b152b142b180b150b140b1b781b451b031) = box27970_13_gram42_run32 :=
  run_from_eq row27970Orientation.signs 32 22 0x72b1b781b271b261b72161b021b0b2a671b4ba7461b38193a253607276b170b1a791b781978152b0327063b960b997b873b8a39571b470b4a19495b391b353b1b7819681b261534194b091b021b071b461b4b27481b3908364b143b152b142b180b150b140b1b781b451b031 box27970_13_gram42_run0_eq (box27970_13_gram42_run32_eq)

def box27970_13_gram42 : Tree 12 := .close 54 0x72b1b781b271b261b72161b021b0b2a671b4ba7461b38193a253607276b170b1a791b781978152b0327063b960b997b873b8a39571b470b4a19495b391b353b1b7819681b261534194b091b021b071b461b4b27481b3908364b143b152b142b180b150b140b1b781b451b031
private theorem box27970_13_gram42_checked : box27970_13_gram42.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram41_left = true :=
  Tree.checkToFrom_close_eq box27970_13_gram42_run (by decide +kernel)

private def box27970_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram41_right.bind (run row27970Orientation.signs 32 0x90a4a062a2b1b26121b0ba90a1b4a19460b2a062b26121b0ba9060b2a062b26194b021b060b961b3ba939083a25360b2325063b9a39561b480b4b27495b39683527384b164b153b150b140b15341b03142b073b875b463b4b04343b152b1b781b451b031))).map Grid.toRows)
private def box27970_13_gram43_run0 : Option (Grid 12) := box27970_13_gram43_run0Rows.map Grid.ofRows
private theorem box27970_13_gram43_run0_eq : (box27970_13_gram41_right.bind (run row27970Orientation.signs 32 0x90a4a062a2b1b26121b0ba90a1b4a19460b2a062b26121b0ba9060b2a062b26194b021b060b961b3ba939083a25360b2325063b9a39561b480b4b27495b39683527384b164b153b150b140b15341b03142b073b875b463b4b04343b152b1b781b451b031)) = box27970_13_gram43_run0 := by decide +kernel

private def box27970_13_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram43_run0.bind (run row27970Orientation.signs 18 0x90a4a062a2b1b26121b0ba90a1b4a19460b2a062b26121b0ba9060b2a062b26194b021b0))).map Grid.toRows)
private def box27970_13_gram43_run32 : Option (Grid 12) := box27970_13_gram43_run32Rows.map Grid.ofRows
private theorem box27970_13_gram43_run32_eq : (box27970_13_gram43_run0.bind (run row27970Orientation.signs 18 0x90a4a062a2b1b26121b0ba90a1b4a19460b2a062b26121b0ba9060b2a062b26194b021b0)) = box27970_13_gram43_run32 := by decide +kernel

private theorem box27970_13_gram43_run : box27970_13_gram41_right.bind (run row27970Orientation.signs 50 0x90a4a062a2b1b26121b0ba90a1b4a19460b2a062b26121b0ba9060b2a062b26194b021b060b961b3ba939083a25360b2325063b9a39561b480b4b27495b39683527384b164b153b150b140b15341b03142b073b875b463b4b04343b152b1b781b451b031) = box27970_13_gram43_run32 :=
  run_from_eq row27970Orientation.signs 32 18 0x90a4a062a2b1b26121b0ba90a1b4a19460b2a062b26121b0ba9060b2a062b26194b021b060b961b3ba939083a25360b2325063b9a39561b480b4b27495b39683527384b164b153b150b140b15341b03142b073b875b463b4b04343b152b1b781b451b031 box27970_13_gram43_run0_eq (box27970_13_gram43_run32_eq)

def box27970_13_gram43 : Tree 12 := .close 50 0x90a4a062a2b1b26121b0ba90a1b4a19460b2a062b26121b0ba9060b2a062b26194b021b060b961b3ba939083a25360b2325063b9a39561b480b4b27495b39683527384b164b153b150b140b15341b03142b073b875b463b4b04343b152b1b781b451b031
private theorem box27970_13_gram43_checked : box27970_13_gram43.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram41_right = true :=
  Tree.checkToFrom_close_eq box27970_13_gram43_run (by decide +kernel)

def box27970_13_gram41 : Tree 12 := .split 11 0x61b3b083809163b9968343b863b498b391b381b343b1 1 11 (60792373792080) box27970_13_gram42 box27970_13_gram43
private theorem box27970_13_gram41_checked : box27970_13_gram41.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram37_right = true :=
  Tree.checkToFrom_split_eq box27970_13_gram41_run box27970_13_gram41_left_eq box27970_13_gram41_right_eq box27970_13_gram42_checked box27970_13_gram43_checked

def box27970_13_gram37 : Tree 12 := .split 1 0xb451 3 11 (-129525835548694) box27970_13_gram38 box27970_13_gram41
private theorem box27970_13_gram37_checked : box27970_13_gram37.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram36_left = true :=
  Tree.checkToFrom_split_eq box27970_13_gram37_run box27970_13_gram37_left_eq box27970_13_gram37_right_eq box27970_13_gram38_checked box27970_13_gram41_checked

private def box27970_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram36_right.bind (run row27970Orientation.signs 18 0x63b9a39580b4a0939683527382715341b041403173b843b875b463b484b143b1b451b031))).map Grid.toRows)
private def box27970_13_gram44_run0 : Option (Grid 12) := box27970_13_gram44_run0Rows.map Grid.ofRows
private theorem box27970_13_gram44_run0_eq : (box27970_13_gram36_right.bind (run row27970Orientation.signs 18 0x63b9a39580b4a0939683527382715341b041403173b843b875b463b484b143b1b451b031)) = box27970_13_gram44_run0 := by decide +kernel

private theorem box27970_13_gram44_run : box27970_13_gram36_right.bind (run row27970Orientation.signs 18 0x63b9a39580b4a0939683527382715341b041403173b843b875b463b484b143b1b451b031) = box27970_13_gram44_run0 :=
  box27970_13_gram44_run0_eq

private def box27970_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram44_run0 0 0 3 11 (-128848201133827) false).map Grid.toRows)
private def box27970_13_gram44_left : Option (Grid 12) := box27970_13_gram44_leftRows.map Grid.ofRows
private theorem box27970_13_gram44_left_eq : splitChild? row27970Orientation.signs box27970_13_gram44_run0 0 0 3 11 (-128848201133827) false = box27970_13_gram44_left := by decide +kernel

private def box27970_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram44_run0 0 0 3 11 (-128848201133827) true).map Grid.toRows)
private def box27970_13_gram44_right : Option (Grid 12) := box27970_13_gram44_rightRows.map Grid.ofRows
private theorem box27970_13_gram44_right_eq : splitChild? row27970Orientation.signs box27970_13_gram44_run0 0 0 3 11 (-128848201133827) true = box27970_13_gram44_right := by decide +kernel

private def box27970_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram44_left.bind (run row27970Orientation.signs 32 0x90a4a053a062a29121909250923060b952b692a6a19496b365b391b391839083a25360b2b3415341403194b0325063b943b852b663b498b365b380b3b083908343b150b1b031))).map Grid.toRows)
private def box27970_13_gram45_run0 : Option (Grid 12) := box27970_13_gram45_run0Rows.map Grid.ofRows
private theorem box27970_13_gram45_run0_eq : (box27970_13_gram44_left.bind (run row27970Orientation.signs 32 0x90a4a053a062a29121909250923060b952b692a6a19496b365b391b391839083a25360b2b3415341403194b0325063b943b852b663b498b365b380b3b083908343b150b1b031)) = box27970_13_gram45_run0 := by decide +kernel

private def box27970_13_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram45_run0.bind (run row27970Orientation.signs 3 0x90a4a053a062))).map Grid.toRows)
private def box27970_13_gram45_run32 : Option (Grid 12) := box27970_13_gram45_run32Rows.map Grid.ofRows
private theorem box27970_13_gram45_run32_eq : (box27970_13_gram45_run0.bind (run row27970Orientation.signs 3 0x90a4a053a062)) = box27970_13_gram45_run32 := by decide +kernel

private theorem box27970_13_gram45_run : box27970_13_gram44_left.bind (run row27970Orientation.signs 35 0x90a4a053a062a29121909250923060b952b692a6a19496b365b391b391839083a25360b2b3415341403194b0325063b943b852b663b498b365b380b3b083908343b150b1b031) = box27970_13_gram45_run32 :=
  run_from_eq row27970Orientation.signs 32 3 0x90a4a053a062a29121909250923060b952b692a6a19496b365b391b391839083a25360b2b3415341403194b0325063b943b852b663b498b365b380b3b083908343b150b1b031 box27970_13_gram45_run0_eq (box27970_13_gram45_run32_eq)

def box27970_13_gram45 : Tree 12 := .close 35 0x90a4a053a062a29121909250923060b952b692a6a19496b365b391b391839083a25360b2b3415341403194b0325063b943b852b663b498b365b380b3b083908343b150b1b031
private theorem box27970_13_gram45_checked : box27970_13_gram45.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram44_left = true :=
  Tree.checkToFrom_close_eq box27970_13_gram45_run (by decide +kernel)

private def box27970_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram44_right.bind (run row27970Orientation.signs 15 0x52b665b361b363b9a39595b385939683a05350b1534143b898b391b3b083))).map Grid.toRows)
private def box27970_13_gram46_run0 : Option (Grid 12) := box27970_13_gram46_run0Rows.map Grid.ofRows
private theorem box27970_13_gram46_run0_eq : (box27970_13_gram44_right.bind (run row27970Orientation.signs 15 0x52b665b361b363b9a39595b385939683a05350b1534143b898b391b3b083)) = box27970_13_gram46_run0 := by decide +kernel

private theorem box27970_13_gram46_run : box27970_13_gram44_right.bind (run row27970Orientation.signs 15 0x52b665b361b363b9a39595b385939683a05350b1534143b898b391b3b083) = box27970_13_gram46_run0 :=
  box27970_13_gram46_run0_eq

private def box27970_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram46_run0 0 0 1 11 (74036406467982) false).map Grid.toRows)
private def box27970_13_gram46_left : Option (Grid 12) := box27970_13_gram46_leftRows.map Grid.ofRows
private theorem box27970_13_gram46_left_eq : splitChild? row27970Orientation.signs box27970_13_gram46_run0 0 0 1 11 (74036406467982) false = box27970_13_gram46_left := by decide +kernel

private def box27970_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_13_gram46_run0 0 0 1 11 (74036406467982) true).map Grid.toRows)
private def box27970_13_gram46_right : Option (Grid 12) := box27970_13_gram46_rightRows.map Grid.ofRows
private theorem box27970_13_gram46_right_eq : splitChild? row27970Orientation.signs box27970_13_gram46_run0 0 0 1 11 (74036406467982) true = box27970_13_gram46_right := by decide +kernel

private def box27970_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram46_left.bind (run row27970Orientation.signs 32 0x40a990a4a062a2b1b26194a0ba9021909250ba4060a992a6a1b4a194a253925360b2a0629281b261ba902190ba40923092a65273ba63a25360b2a062b26194b03250213060b973b8528752b6a395a09575b496b395b365b385939083a25360b2b7818271b26153414031325043b8528775b463b471b461b480b364b143b150b1b781b451b031))).map Grid.toRows)
private def box27970_13_gram47_run0 : Option (Grid 12) := box27970_13_gram47_run0Rows.map Grid.ofRows
private theorem box27970_13_gram47_run0_eq : (box27970_13_gram46_left.bind (run row27970Orientation.signs 32 0x40a990a4a062a2b1b26194a0ba9021909250ba4060a992a6a1b4a194a253925360b2a0629281b261ba902190ba40923092a65273ba63a25360b2a062b26194b03250213060b973b8528752b6a395a09575b496b395b365b385939083a25360b2b7818271b26153414031325043b8528775b463b471b461b480b364b143b150b1b781b451b031)) = box27970_13_gram47_run0 := by decide +kernel

private def box27970_13_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram47_run0.bind (run row27970Orientation.signs 32 0x40a990a4a062a2b1b26194a0ba9021909250ba4060a992a6a1b4a194a253925360b2a0629281b261ba902190ba40923092a65273ba63a25360b2a062b26194b03250213060b9))).map Grid.toRows)
private def box27970_13_gram47_run32 : Option (Grid 12) := box27970_13_gram47_run32Rows.map Grid.ofRows
private theorem box27970_13_gram47_run32_eq : (box27970_13_gram47_run0.bind (run row27970Orientation.signs 32 0x40a990a4a062a2b1b26194a0ba9021909250ba4060a992a6a1b4a194a253925360b2a0629281b261ba902190ba40923092a65273ba63a25360b2a062b26194b03250213060b9)) = box27970_13_gram47_run32 := by decide +kernel

private def box27970_13_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram47_run32.bind (run row27970Orientation.signs 3 0x40a990a4a062))).map Grid.toRows)
private def box27970_13_gram47_run64 : Option (Grid 12) := box27970_13_gram47_run64Rows.map Grid.ofRows
private theorem box27970_13_gram47_run64_eq : (box27970_13_gram47_run32.bind (run row27970Orientation.signs 3 0x40a990a4a062)) = box27970_13_gram47_run64 := by decide +kernel

private theorem box27970_13_gram47_run : box27970_13_gram46_left.bind (run row27970Orientation.signs 67 0x40a990a4a062a2b1b26194a0ba9021909250ba4060a992a6a1b4a194a253925360b2a0629281b261ba902190ba40923092a65273ba63a25360b2a062b26194b03250213060b973b8528752b6a395a09575b496b395b365b385939083a25360b2b7818271b26153414031325043b8528775b463b471b461b480b364b143b150b1b781b451b031) = box27970_13_gram47_run64 :=
  run_from_eq row27970Orientation.signs 32 35 0x40a990a4a062a2b1b26194a0ba9021909250ba4060a992a6a1b4a194a253925360b2a0629281b261ba902190ba40923092a65273ba63a25360b2a062b26194b03250213060b973b8528752b6a395a09575b496b395b365b385939083a25360b2b7818271b26153414031325043b8528775b463b471b461b480b364b143b150b1b781b451b031 box27970_13_gram47_run0_eq (run_from_eq row27970Orientation.signs 32 3 0x40a990a4a062a2b1b26194a0ba9021909250ba4060a992a6a1b4a194a253925360b2a0629281b261ba902190ba40923092a65273ba63a25360b2a062b26194b03250213060b9 box27970_13_gram47_run32_eq (box27970_13_gram47_run64_eq))

def box27970_13_gram47 : Tree 12 := .close 67 0x40a990a4a062a2b1b26194a0ba9021909250ba4060a992a6a1b4a194a253925360b2a0629281b261ba902190ba40923092a65273ba63a25360b2a062b26194b03250213060b973b8528752b6a395a09575b496b395b365b385939083a25360b2b7818271b26153414031325043b8528775b463b471b461b480b364b143b150b1b781b451b031
private theorem box27970_13_gram47_checked : box27970_13_gram47.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram46_left = true :=
  Tree.checkToFrom_close_eq box27970_13_gram47_run (by decide +kernel)

private def box27970_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_13_gram46_right.bind (run row27970Orientation.signs 23 0x90a4a06294b09083a253605360b2b26140313250a3b9528775b465b461b4ba5464b361b380b350b1b781b451b031))).map Grid.toRows)
private def box27970_13_gram48_run0 : Option (Grid 12) := box27970_13_gram48_run0Rows.map Grid.ofRows
private theorem box27970_13_gram48_run0_eq : (box27970_13_gram46_right.bind (run row27970Orientation.signs 23 0x90a4a06294b09083a253605360b2b26140313250a3b9528775b465b461b4ba5464b361b380b350b1b781b451b031)) = box27970_13_gram48_run0 := by decide +kernel

private theorem box27970_13_gram48_run : box27970_13_gram46_right.bind (run row27970Orientation.signs 23 0x90a4a06294b09083a253605360b2b26140313250a3b9528775b465b461b4ba5464b361b380b350b1b781b451b031) = box27970_13_gram48_run0 :=
  box27970_13_gram48_run0_eq

def box27970_13_gram48 : Tree 12 := .close 23 0x90a4a06294b09083a253605360b2b26140313250a3b9528775b465b461b4ba5464b361b380b350b1b781b451b031
private theorem box27970_13_gram48_checked : box27970_13_gram48.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram46_right = true :=
  Tree.checkToFrom_close_eq box27970_13_gram48_run (by decide +kernel)

def box27970_13_gram46 : Tree 12 := .split 15 0x52b665b361b363b9a39595b385939683a05350b1534143b898b391b3b083 1 11 (74036406467982) box27970_13_gram47 box27970_13_gram48
private theorem box27970_13_gram46_checked : box27970_13_gram46.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram44_right = true :=
  Tree.checkToFrom_split_eq box27970_13_gram46_run box27970_13_gram46_left_eq box27970_13_gram46_right_eq box27970_13_gram47_checked box27970_13_gram48_checked

def box27970_13_gram44 : Tree 12 := .split 18 0x63b9a39580b4a0939683527382715341b041403173b843b875b463b484b143b1b451b031 3 11 (-128848201133827) box27970_13_gram45 box27970_13_gram46
private theorem box27970_13_gram44_checked : box27970_13_gram44.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram36_right = true :=
  Tree.checkToFrom_split_eq box27970_13_gram44_run box27970_13_gram44_left_eq box27970_13_gram44_right_eq box27970_13_gram45_checked box27970_13_gram46_checked

def box27970_13_gram36 : Tree 12 := .split 2 0x918398b3 1 11 (67414390130031) box27970_13_gram37 box27970_13_gram44
private theorem box27970_13_gram36_checked : box27970_13_gram36.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram34_right = true :=
  Tree.checkToFrom_split_eq box27970_13_gram36_run box27970_13_gram36_left_eq box27970_13_gram36_right_eq box27970_13_gram37_checked box27970_13_gram44_checked

def box27970_13_gram34 : Tree 12 := .split 5 0x63b975b484b1b781b451 3 11 (-140730532128436) box27970_13_gram35 box27970_13_gram36
theorem box27970_13_gram34_checked : box27970_13_gram34.checkToFrom row27970Orientation.signs (fun _ => false) box27970_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box27970_13_gram34_run box27970_13_gram34_left_eq box27970_13_gram34_right_eq box27970_13_gram35_checked box27970_13_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
