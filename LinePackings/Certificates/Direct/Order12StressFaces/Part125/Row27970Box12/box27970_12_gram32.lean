module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box12.Bounds

/-! # Gram checks for row 27970 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram10_right.bind (run row27970Orientation.signs 4 0x75b484b1b781b451))).map Grid.toRows)
private def box27970_12_gram32_run0 : Option (Grid 12) := box27970_12_gram32_run0Rows.map Grid.ofRows
private theorem box27970_12_gram32_run0_eq : (box27970_12_gram10_right.bind (run row27970Orientation.signs 4 0x75b484b1b781b451)) = box27970_12_gram32_run0 := by decide +kernel

private theorem box27970_12_gram32_run : box27970_12_gram10_right.bind (run row27970Orientation.signs 4 0x75b484b1b781b451) = box27970_12_gram32_run0 :=
  box27970_12_gram32_run0_eq

private def box27970_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram32_run0 0 0 3 11 (-140339654262072) false).map Grid.toRows)
private def box27970_12_gram32_left : Option (Grid 12) := box27970_12_gram32_leftRows.map Grid.ofRows
private theorem box27970_12_gram32_left_eq : splitChild? row27970Orientation.signs box27970_12_gram32_run0 0 0 3 11 (-140339654262072) false = box27970_12_gram32_left := by decide +kernel

private def box27970_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram32_run0 0 0 3 11 (-140339654262072) true).map Grid.toRows)
private def box27970_12_gram32_right : Option (Grid 12) := box27970_12_gram32_rightRows.map Grid.ofRows
private theorem box27970_12_gram32_right_eq : splitChild? row27970Orientation.signs box27970_12_gram32_run0 0 0 3 11 (-140339654262072) true = box27970_12_gram32_right := by decide +kernel

private def box27970_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram32_left.bind (run row27970Orientation.signs 32 0xa310a3b9a1b4a062a2b1b261ba9021909250ba4060a992a6a18661b4a893819396839083a253a05360b2a06264b150b19281803132502130a3b96083b2735273ba63a25360b23250a3b973b892b752b675b463b498b365b391b361b3b2735273ba63b781325063b973b852b6a39575b465b3819396839183b08343b150b1b78197818271b3415341403163b998b391b381939683b083527343b18091b341534163b997b873b843b863b498b391b343b1b031))).map Grid.toRows)
private def box27970_12_gram33_run0 : Option (Grid 12) := box27970_12_gram33_run0Rows.map Grid.ofRows
private theorem box27970_12_gram33_run0_eq : (box27970_12_gram32_left.bind (run row27970Orientation.signs 32 0xa310a3b9a1b4a062a2b1b261ba9021909250ba4060a992a6a18661b4a893819396839083a253a05360b2a06264b150b19281803132502130a3b96083b2735273ba63a25360b23250a3b973b892b752b675b463b498b365b391b361b3b2735273ba63b781325063b973b852b6a39575b465b3819396839183b08343b150b1b78197818271b3415341403163b998b391b381939683b083527343b18091b341534163b997b873b843b863b498b391b343b1b031)) = box27970_12_gram33_run0 := by decide +kernel

private def box27970_12_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram33_run0.bind (run row27970Orientation.signs 32 0xa310a3b9a1b4a062a2b1b261ba9021909250ba4060a992a6a18661b4a893819396839083a253a05360b2a06264b150b19281803132502130a3b96083b2735273ba63a25360b23250a3b973b892b752b675b463b498b365b391b361b3b2735273ba63b781325063b973b852b6a39575b465b3))).map Grid.toRows)
private def box27970_12_gram33_run32 : Option (Grid 12) := box27970_12_gram33_run32Rows.map Grid.ofRows
private theorem box27970_12_gram33_run32_eq : (box27970_12_gram33_run0.bind (run row27970Orientation.signs 32 0xa310a3b9a1b4a062a2b1b261ba9021909250ba4060a992a6a18661b4a893819396839083a253a05360b2a06264b150b19281803132502130a3b96083b2735273ba63a25360b23250a3b973b892b752b675b463b498b365b391b361b3b2735273ba63b781325063b973b852b6a39575b465b3)) = box27970_12_gram33_run32 := by decide +kernel

private def box27970_12_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram33_run32.bind (run row27970Orientation.signs 25 0xa310a3b9a1b4a062a2b1b261ba9021909250ba4060a992a6a18661b4a893819396839083a253a05360b2a06264b150b19281))).map Grid.toRows)
private def box27970_12_gram33_run64 : Option (Grid 12) := box27970_12_gram33_run64Rows.map Grid.ofRows
private theorem box27970_12_gram33_run64_eq : (box27970_12_gram33_run32.bind (run row27970Orientation.signs 25 0xa310a3b9a1b4a062a2b1b261ba9021909250ba4060a992a6a18661b4a893819396839083a253a05360b2a06264b150b19281)) = box27970_12_gram33_run64 := by decide +kernel

private theorem box27970_12_gram33_run : box27970_12_gram32_left.bind (run row27970Orientation.signs 89 0xa310a3b9a1b4a062a2b1b261ba9021909250ba4060a992a6a18661b4a893819396839083a253a05360b2a06264b150b19281803132502130a3b96083b2735273ba63a25360b23250a3b973b892b752b675b463b498b365b391b361b3b2735273ba63b781325063b973b852b6a39575b465b3819396839183b08343b150b1b78197818271b3415341403163b998b391b381939683b083527343b18091b341534163b997b873b843b863b498b391b343b1b031) = box27970_12_gram33_run64 :=
  run_from_eq row27970Orientation.signs 32 57 0xa310a3b9a1b4a062a2b1b261ba9021909250ba4060a992a6a18661b4a893819396839083a253a05360b2a06264b150b19281803132502130a3b96083b2735273ba63a25360b23250a3b973b892b752b675b463b498b365b391b361b3b2735273ba63b781325063b973b852b6a39575b465b3819396839183b08343b150b1b78197818271b3415341403163b998b391b381939683b083527343b18091b341534163b997b873b843b863b498b391b343b1b031 box27970_12_gram33_run0_eq (run_from_eq row27970Orientation.signs 32 25 0xa310a3b9a1b4a062a2b1b261ba9021909250ba4060a992a6a18661b4a893819396839083a253a05360b2a06264b150b19281803132502130a3b96083b2735273ba63a25360b23250a3b973b892b752b675b463b498b365b391b361b3b2735273ba63b781325063b973b852b6a39575b465b3 box27970_12_gram33_run32_eq (box27970_12_gram33_run64_eq))

def box27970_12_gram33 : Tree 12 := .close 89 0xa310a3b9a1b4a062a2b1b261ba9021909250ba4060a992a6a18661b4a893819396839083a253a05360b2a06264b150b19281803132502130a3b96083b2735273ba63a25360b23250a3b973b892b752b675b463b498b365b391b361b3b2735273ba63b781325063b973b852b6a39575b465b3819396839183b08343b150b1b78197818271b3415341403163b998b391b381939683b083527343b18091b341534163b997b873b843b863b498b391b343b1b031
private theorem box27970_12_gram33_checked : box27970_12_gram33.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram32_left = true :=
  Tree.checkToFrom_close_eq box27970_12_gram33_run (by decide +kernel)

private def box27970_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram32_right.bind (run row27970Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27970_12_gram34_run0 : Option (Grid 12) := box27970_12_gram34_run0Rows.map Grid.ofRows
private theorem box27970_12_gram34_run0_eq : (box27970_12_gram32_right.bind (run row27970Orientation.signs 1 0x98b3)) = box27970_12_gram34_run0 := by decide +kernel

private theorem box27970_12_gram34_run : box27970_12_gram32_right.bind (run row27970Orientation.signs 1 0x98b3) = box27970_12_gram34_run0 :=
  box27970_12_gram34_run0_eq

private def box27970_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram34_run0 0 0 1 11 (67241948266042) false).map Grid.toRows)
private def box27970_12_gram34_left : Option (Grid 12) := box27970_12_gram34_leftRows.map Grid.ofRows
private theorem box27970_12_gram34_left_eq : splitChild? row27970Orientation.signs box27970_12_gram34_run0 0 0 1 11 (67241948266042) false = box27970_12_gram34_left := by decide +kernel

private def box27970_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram34_run0 0 0 1 11 (67241948266042) true).map Grid.toRows)
private def box27970_12_gram34_right : Option (Grid 12) := box27970_12_gram34_rightRows.map Grid.ofRows
private theorem box27970_12_gram34_right_eq : splitChild? row27970Orientation.signs box27970_12_gram34_run0 0 0 1 11 (67241948266042) true = box27970_12_gram34_right := by decide +kernel

private def box27970_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram34_left.bind (run row27970Orientation.signs 1 0xb451))).map Grid.toRows)
private def box27970_12_gram35_run0 : Option (Grid 12) := box27970_12_gram35_run0Rows.map Grid.ofRows
private theorem box27970_12_gram35_run0_eq : (box27970_12_gram34_left.bind (run row27970Orientation.signs 1 0xb451)) = box27970_12_gram35_run0 := by decide +kernel

private theorem box27970_12_gram35_run : box27970_12_gram34_left.bind (run row27970Orientation.signs 1 0xb451) = box27970_12_gram35_run0 :=
  box27970_12_gram35_run0_eq

private def box27970_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram35_run0 0 0 3 11 (-128964504984311) false).map Grid.toRows)
private def box27970_12_gram35_left : Option (Grid 12) := box27970_12_gram35_leftRows.map Grid.ofRows
private theorem box27970_12_gram35_left_eq : splitChild? row27970Orientation.signs box27970_12_gram35_run0 0 0 3 11 (-128964504984311) false = box27970_12_gram35_left := by decide +kernel

private def box27970_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram35_run0 0 0 3 11 (-128964504984311) true).map Grid.toRows)
private def box27970_12_gram35_right : Option (Grid 12) := box27970_12_gram35_rightRows.map Grid.ofRows
private theorem box27970_12_gram35_right_eq : splitChild? row27970Orientation.signs box27970_12_gram35_run0 0 0 3 11 (-128964504984311) true = box27970_12_gram35_right := by decide +kernel

private def box27970_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram35_left.bind (run row27970Orientation.signs 32 0xa3b9ba632130a3b9ba633250a3b9b0835273ba6352b675b465b361b380b3b08350b18091827163b985938193a09396839183b0838091534163b973b843b863b498b391b343b1b031))).map Grid.toRows)
private def box27970_12_gram36_run0 : Option (Grid 12) := box27970_12_gram36_run0Rows.map Grid.ofRows
private theorem box27970_12_gram36_run0_eq : (box27970_12_gram35_left.bind (run row27970Orientation.signs 32 0xa3b9ba632130a3b9ba633250a3b9b0835273ba6352b675b465b361b380b3b08350b18091827163b985938193a09396839183b0838091534163b973b843b863b498b391b343b1b031)) = box27970_12_gram36_run0 := by decide +kernel

private def box27970_12_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram36_run0.bind (run row27970Orientation.signs 4 0xa3b9ba632130a3b9))).map Grid.toRows)
private def box27970_12_gram36_run32 : Option (Grid 12) := box27970_12_gram36_run32Rows.map Grid.ofRows
private theorem box27970_12_gram36_run32_eq : (box27970_12_gram36_run0.bind (run row27970Orientation.signs 4 0xa3b9ba632130a3b9)) = box27970_12_gram36_run32 := by decide +kernel

private theorem box27970_12_gram36_run : box27970_12_gram35_left.bind (run row27970Orientation.signs 36 0xa3b9ba632130a3b9ba633250a3b9b0835273ba6352b675b465b361b380b3b08350b18091827163b985938193a09396839183b0838091534163b973b843b863b498b391b343b1b031) = box27970_12_gram36_run32 :=
  run_from_eq row27970Orientation.signs 32 4 0xa3b9ba632130a3b9ba633250a3b9b0835273ba6352b675b465b361b380b3b08350b18091827163b985938193a09396839183b0838091534163b973b843b863b498b391b343b1b031 box27970_12_gram36_run0_eq (box27970_12_gram36_run32_eq)

private def box27970_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram36_run32 0 0 1 11 (60466317135778) false).map Grid.toRows)
private def box27970_12_gram36_left : Option (Grid 12) := box27970_12_gram36_leftRows.map Grid.ofRows
private theorem box27970_12_gram36_left_eq : splitChild? row27970Orientation.signs box27970_12_gram36_run32 0 0 1 11 (60466317135778) false = box27970_12_gram36_left := by decide +kernel

private def box27970_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram36_run32 0 0 1 11 (60466317135778) true).map Grid.toRows)
private def box27970_12_gram36_right : Option (Grid 12) := box27970_12_gram36_rightRows.map Grid.ofRows
private theorem box27970_12_gram36_right_eq : splitChild? row27970Orientation.signs box27970_12_gram36_run32 0 0 1 11 (60466317135778) true = box27970_12_gram36_right := by decide +kernel

private def box27970_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram36_left.bind (run row27970Orientation.signs 32 0xb0a4b094a062a2b1b26194a0ba90219060a992a6a1b4a094a062a2b1b26194a0ba9092302130a1b4a062ba903250ba4052b665b361b3a25360b2a062b26194b03250213063b960b952b6a19496b365b3968390835273a253a05360b2b261534194b0325073b843b8528775b463b461b480b384b164b143b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_12_gram37_run0 : Option (Grid 12) := box27970_12_gram37_run0Rows.map Grid.ofRows
private theorem box27970_12_gram37_run0_eq : (box27970_12_gram36_left.bind (run row27970Orientation.signs 32 0xb0a4b094a062a2b1b26194a0ba90219060a992a6a1b4a094a062a2b1b26194a0ba9092302130a1b4a062ba903250ba4052b665b361b3a25360b2a062b26194b03250213063b960b952b6a19496b365b3968390835273a253a05360b2b261534194b0325073b843b8528775b463b461b480b384b164b143b150b140b1b781b451b031)) = box27970_12_gram37_run0 := by decide +kernel

private def box27970_12_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram37_run0.bind (run row27970Orientation.signs 32 0xb0a4b094a062a2b1b26194a0ba90219060a992a6a1b4a094a062a2b1b26194a0ba9092302130a1b4a062ba903250ba4052b665b361b3a25360b2a062b26194b03250))).map Grid.toRows)
private def box27970_12_gram37_run32 : Option (Grid 12) := box27970_12_gram37_run32Rows.map Grid.ofRows
private theorem box27970_12_gram37_run32_eq : (box27970_12_gram37_run0.bind (run row27970Orientation.signs 32 0xb0a4b094a062a2b1b26194a0ba90219060a992a6a1b4a094a062a2b1b26194a0ba9092302130a1b4a062ba903250ba4052b665b361b3a25360b2a062b26194b03250)) = box27970_12_gram37_run32 := by decide +kernel

private def box27970_12_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram37_run32.bind (run row27970Orientation.signs 1 0xb0a4))).map Grid.toRows)
private def box27970_12_gram37_run64 : Option (Grid 12) := box27970_12_gram37_run64Rows.map Grid.ofRows
private theorem box27970_12_gram37_run64_eq : (box27970_12_gram37_run32.bind (run row27970Orientation.signs 1 0xb0a4)) = box27970_12_gram37_run64 := by decide +kernel

private theorem box27970_12_gram37_run : box27970_12_gram36_left.bind (run row27970Orientation.signs 65 0xb0a4b094a062a2b1b26194a0ba90219060a992a6a1b4a094a062a2b1b26194a0ba9092302130a1b4a062ba903250ba4052b665b361b3a25360b2a062b26194b03250213063b960b952b6a19496b365b3968390835273a253a05360b2b261534194b0325073b843b8528775b463b461b480b384b164b143b150b140b1b781b451b031) = box27970_12_gram37_run64 :=
  run_from_eq row27970Orientation.signs 32 33 0xb0a4b094a062a2b1b26194a0ba90219060a992a6a1b4a094a062a2b1b26194a0ba9092302130a1b4a062ba903250ba4052b665b361b3a25360b2a062b26194b03250213063b960b952b6a19496b365b3968390835273a253a05360b2b261534194b0325073b843b8528775b463b461b480b384b164b143b150b140b1b781b451b031 box27970_12_gram37_run0_eq (run_from_eq row27970Orientation.signs 32 1 0xb0a4b094a062a2b1b26194a0ba90219060a992a6a1b4a094a062a2b1b26194a0ba9092302130a1b4a062ba903250ba4052b665b361b3a25360b2a062b26194b03250 box27970_12_gram37_run32_eq (box27970_12_gram37_run64_eq))

def box27970_12_gram37 : Tree 12 := .close 65 0xb0a4b094a062a2b1b26194a0ba90219060a992a6a1b4a094a062a2b1b26194a0ba9092302130a1b4a062ba903250ba4052b665b361b3a25360b2a062b26194b03250213063b960b952b6a19496b365b3968390835273a253a05360b2b261534194b0325073b843b8528775b463b461b480b384b164b143b150b140b1b781b451b031
private theorem box27970_12_gram37_checked : box27970_12_gram37.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram36_left = true :=
  Tree.checkToFrom_close_eq box27970_12_gram37_run (by decide +kernel)

private def box27970_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram36_right.bind (run row27970Orientation.signs 21 0x90a4a06294b060b99083a25360b2b2615341325043b8528775b461b461b380b350b140b1b781b451b031))).map Grid.toRows)
private def box27970_12_gram38_run0 : Option (Grid 12) := box27970_12_gram38_run0Rows.map Grid.ofRows
private theorem box27970_12_gram38_run0_eq : (box27970_12_gram36_right.bind (run row27970Orientation.signs 21 0x90a4a06294b060b99083a25360b2b2615341325043b8528775b461b461b380b350b140b1b781b451b031)) = box27970_12_gram38_run0 := by decide +kernel

private theorem box27970_12_gram38_run : box27970_12_gram36_right.bind (run row27970Orientation.signs 21 0x90a4a06294b060b99083a25360b2b2615341325043b8528775b461b461b380b350b140b1b781b451b031) = box27970_12_gram38_run0 :=
  box27970_12_gram38_run0_eq

def box27970_12_gram38 : Tree 12 := .close 21 0x90a4a06294b060b99083a25360b2b2615341325043b8528775b461b461b380b350b140b1b781b451b031
private theorem box27970_12_gram38_checked : box27970_12_gram38.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box27970_12_gram38_run (by decide +kernel)

def box27970_12_gram36 : Tree 12 := .split 36 0xa3b9ba632130a3b9ba633250a3b9b0835273ba6352b675b465b361b380b3b08350b18091827163b985938193a09396839183b0838091534163b973b843b863b498b391b343b1b031 1 11 (60466317135778) box27970_12_gram37 box27970_12_gram38
private theorem box27970_12_gram36_checked : box27970_12_gram36.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram35_left = true :=
  Tree.checkToFrom_split_eq box27970_12_gram36_run box27970_12_gram36_left_eq box27970_12_gram36_right_eq box27970_12_gram37_checked box27970_12_gram38_checked

private def box27970_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram35_right.bind (run row27970Orientation.signs 17 0x61b3a093908380b1b03163b99683b083809163b943b891b863b498b391b381b343b1))).map Grid.toRows)
private def box27970_12_gram39_run0 : Option (Grid 12) := box27970_12_gram39_run0Rows.map Grid.ofRows
private theorem box27970_12_gram39_run0_eq : (box27970_12_gram35_right.bind (run row27970Orientation.signs 17 0x61b3a093908380b1b03163b99683b083809163b943b891b863b498b391b381b343b1)) = box27970_12_gram39_run0 := by decide +kernel

private theorem box27970_12_gram39_run : box27970_12_gram35_right.bind (run row27970Orientation.signs 17 0x61b3a093908380b1b03163b99683b083809163b943b891b863b498b391b381b343b1) = box27970_12_gram39_run0 :=
  box27970_12_gram39_run0_eq

private def box27970_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram39_run0 0 0 1 11 (60466317135778) false).map Grid.toRows)
private def box27970_12_gram39_left : Option (Grid 12) := box27970_12_gram39_leftRows.map Grid.ofRows
private theorem box27970_12_gram39_left_eq : splitChild? row27970Orientation.signs box27970_12_gram39_run0 0 0 1 11 (60466317135778) false = box27970_12_gram39_left := by decide +kernel

private def box27970_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram39_run0 0 0 1 11 (60466317135778) true).map Grid.toRows)
private def box27970_12_gram39_right : Option (Grid 12) := box27970_12_gram39_rightRows.map Grid.ofRows
private theorem box27970_12_gram39_right_eq : splitChild? row27970Orientation.signs box27970_12_gram39_run0 0 0 1 11 (60466317135778) true = box27970_12_gram39_right := by decide +kernel

private def box27970_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram39_left.bind (run row27970Orientation.signs 21 0x4063607276b170b1b78163b960b996b471b461b48193b78194b391b381b364b143b140b1b451b03191b0))).map Grid.toRows)
private def box27970_12_gram40_run0 : Option (Grid 12) := box27970_12_gram40_run0Rows.map Grid.ofRows
private theorem box27970_12_gram40_run0_eq : (box27970_12_gram39_left.bind (run row27970Orientation.signs 21 0x4063607276b170b1b78163b960b996b471b461b48193b78194b391b381b364b143b140b1b451b03191b0)) = box27970_12_gram40_run0 := by decide +kernel

private theorem box27970_12_gram40_run : box27970_12_gram39_left.bind (run row27970Orientation.signs 21 0x4063607276b170b1b78163b960b996b471b461b48193b78194b391b381b364b143b140b1b451b03191b0) = box27970_12_gram40_run0 :=
  box27970_12_gram40_run0_eq

def box27970_12_gram40 : Tree 12 := .close 21 0x4063607276b170b1b78163b960b996b471b461b48193b78194b391b381b364b143b140b1b451b03191b0
private theorem box27970_12_gram40_checked : box27970_12_gram40.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram39_left = true :=
  Tree.checkToFrom_close_eq box27970_12_gram40_run (by decide +kernel)

private def box27970_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram39_right.bind (run row27970Orientation.signs 32 0x90a4a062a2b0ba90a25360b2a062b26194b052b021b0321060b9a253a05360b2b26121b03210a39595b3968390835273b261534121b073b875b463b461b480b4b27461b384b164b143b152b142b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_12_gram41_run0 : Option (Grid 12) := box27970_12_gram41_run0Rows.map Grid.ofRows
private theorem box27970_12_gram41_run0_eq : (box27970_12_gram39_right.bind (run row27970Orientation.signs 32 0x90a4a062a2b0ba90a25360b2a062b26194b052b021b0321060b9a253a05360b2b26121b03210a39595b3968390835273b261534121b073b875b463b461b480b4b27461b384b164b143b152b142b150b140b1b781b451b031)) = box27970_12_gram41_run0 := by decide +kernel

private def box27970_12_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram41_run0.bind (run row27970Orientation.signs 12 0x90a4a062a2b0ba90a25360b2a062b26194b052b021b03210))).map Grid.toRows)
private def box27970_12_gram41_run32 : Option (Grid 12) := box27970_12_gram41_run32Rows.map Grid.ofRows
private theorem box27970_12_gram41_run32_eq : (box27970_12_gram41_run0.bind (run row27970Orientation.signs 12 0x90a4a062a2b0ba90a25360b2a062b26194b052b021b03210)) = box27970_12_gram41_run32 := by decide +kernel

private theorem box27970_12_gram41_run : box27970_12_gram39_right.bind (run row27970Orientation.signs 44 0x90a4a062a2b0ba90a25360b2a062b26194b052b021b0321060b9a253a05360b2b26121b03210a39595b3968390835273b261534121b073b875b463b461b480b4b27461b384b164b143b152b142b150b140b1b781b451b031) = box27970_12_gram41_run32 :=
  run_from_eq row27970Orientation.signs 32 12 0x90a4a062a2b0ba90a25360b2a062b26194b052b021b0321060b9a253a05360b2b26121b03210a39595b3968390835273b261534121b073b875b463b461b480b4b27461b384b164b143b152b142b150b140b1b781b451b031 box27970_12_gram41_run0_eq (box27970_12_gram41_run32_eq)

def box27970_12_gram41 : Tree 12 := .close 44 0x90a4a062a2b0ba90a25360b2a062b26194b052b021b0321060b9a253a05360b2b26121b03210a39595b3968390835273b261534121b073b875b463b461b480b4b27461b384b164b143b152b142b150b140b1b781b451b031
private theorem box27970_12_gram41_checked : box27970_12_gram41.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram39_right = true :=
  Tree.checkToFrom_close_eq box27970_12_gram41_run (by decide +kernel)

def box27970_12_gram39 : Tree 12 := .split 17 0x61b3a093908380b1b03163b99683b083809163b943b891b863b498b391b381b343b1 1 11 (60466317135778) box27970_12_gram40 box27970_12_gram41
private theorem box27970_12_gram39_checked : box27970_12_gram39.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box27970_12_gram39_run box27970_12_gram39_left_eq box27970_12_gram39_right_eq box27970_12_gram40_checked box27970_12_gram41_checked

def box27970_12_gram35 : Tree 12 := .split 1 0xb451 3 11 (-128964504984311) box27970_12_gram36 box27970_12_gram39
private theorem box27970_12_gram35_checked : box27970_12_gram35.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram34_left = true :=
  Tree.checkToFrom_split_eq box27970_12_gram35_run box27970_12_gram35_left_eq box27970_12_gram35_right_eq box27970_12_gram36_checked box27970_12_gram39_checked

private def box27970_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram34_right.bind (run row27970Orientation.signs 19 0x80b4b08363b9a39580b4a09352735341b041403173b843b875b463b461b484b143b1b451b031))).map Grid.toRows)
private def box27970_12_gram42_run0 : Option (Grid 12) := box27970_12_gram42_run0Rows.map Grid.ofRows
private theorem box27970_12_gram42_run0_eq : (box27970_12_gram34_right.bind (run row27970Orientation.signs 19 0x80b4b08363b9a39580b4a09352735341b041403173b843b875b463b461b484b143b1b451b031)) = box27970_12_gram42_run0 := by decide +kernel

private theorem box27970_12_gram42_run : box27970_12_gram34_right.bind (run row27970Orientation.signs 19 0x80b4b08363b9a39580b4a09352735341b041403173b843b875b463b461b484b143b1b451b031) = box27970_12_gram42_run0 :=
  box27970_12_gram42_run0_eq

private def box27970_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram42_run0 0 0 3 11 (-128964504984311) false).map Grid.toRows)
private def box27970_12_gram42_left : Option (Grid 12) := box27970_12_gram42_leftRows.map Grid.ofRows
private theorem box27970_12_gram42_left_eq : splitChild? row27970Orientation.signs box27970_12_gram42_run0 0 0 3 11 (-128964504984311) false = box27970_12_gram42_left := by decide +kernel

private def box27970_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram42_run0 0 0 3 11 (-128964504984311) true).map Grid.toRows)
private def box27970_12_gram42_right : Option (Grid 12) := box27970_12_gram42_rightRows.map Grid.ofRows
private theorem box27970_12_gram42_right_eq : splitChild? row27970Orientation.signs box27970_12_gram42_run0 0 0 3 11 (-128964504984311) true = box27970_12_gram42_right := by decide +kernel

private def box27970_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram42_left.bind (run row27970Orientation.signs 32 0x90a4a062a29194b0219092509230213060b952b692a6a19496b365b3918390835273a25350b1b3415341403194b021b0325063b943b863b498b352b391b380b39683b0839083a05360b263b143b180b150b1b031))).map Grid.toRows)
private def box27970_12_gram43_run0 : Option (Grid 12) := box27970_12_gram43_run0Rows.map Grid.ofRows
private theorem box27970_12_gram43_run0_eq : (box27970_12_gram42_left.bind (run row27970Orientation.signs 32 0x90a4a062a29194b0219092509230213060b952b692a6a19496b365b3918390835273a25350b1b3415341403194b021b0325063b943b863b498b352b391b380b39683b0839083a05360b263b143b180b150b1b031)) = box27970_12_gram43_run0 := by decide +kernel

private def box27970_12_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram43_run0.bind (run row27970Orientation.signs 10 0x90a4a062a29194b0219092509230213060b952b6))).map Grid.toRows)
private def box27970_12_gram43_run32 : Option (Grid 12) := box27970_12_gram43_run32Rows.map Grid.ofRows
private theorem box27970_12_gram43_run32_eq : (box27970_12_gram43_run0.bind (run row27970Orientation.signs 10 0x90a4a062a29194b0219092509230213060b952b6)) = box27970_12_gram43_run32 := by decide +kernel

private theorem box27970_12_gram43_run : box27970_12_gram42_left.bind (run row27970Orientation.signs 42 0x90a4a062a29194b0219092509230213060b952b692a6a19496b365b3918390835273a25350b1b3415341403194b021b0325063b943b863b498b352b391b380b39683b0839083a05360b263b143b180b150b1b031) = box27970_12_gram43_run32 :=
  run_from_eq row27970Orientation.signs 32 10 0x90a4a062a29194b0219092509230213060b952b692a6a19496b365b3918390835273a25350b1b3415341403194b021b0325063b943b863b498b352b391b380b39683b0839083a05360b263b143b180b150b1b031 box27970_12_gram43_run0_eq (box27970_12_gram43_run32_eq)

def box27970_12_gram43 : Tree 12 := .close 42 0x90a4a062a29194b0219092509230213060b952b692a6a19496b365b3918390835273a25350b1b3415341403194b021b0325063b943b863b498b352b391b380b39683b0839083a05360b263b143b180b150b1b031
private theorem box27970_12_gram43_checked : box27970_12_gram43.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram42_left = true :=
  Tree.checkToFrom_close_eq box27970_12_gram43_run (by decide +kernel)

private def box27970_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram42_right.bind (run row27970Orientation.signs 9 0x52b665b361b363b98593968398b391b3b083))).map Grid.toRows)
private def box27970_12_gram44_run0 : Option (Grid 12) := box27970_12_gram44_run0Rows.map Grid.ofRows
private theorem box27970_12_gram44_run0_eq : (box27970_12_gram42_right.bind (run row27970Orientation.signs 9 0x52b665b361b363b98593968398b391b3b083)) = box27970_12_gram44_run0 := by decide +kernel

private theorem box27970_12_gram44_run : box27970_12_gram42_right.bind (run row27970Orientation.signs 9 0x52b665b361b363b98593968398b391b3b083) = box27970_12_gram44_run0 :=
  box27970_12_gram44_run0_eq

private def box27970_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram44_run0 0 0 1 11 (74017579396306) false).map Grid.toRows)
private def box27970_12_gram44_left : Option (Grid 12) := box27970_12_gram44_leftRows.map Grid.ofRows
private theorem box27970_12_gram44_left_eq : splitChild? row27970Orientation.signs box27970_12_gram44_run0 0 0 1 11 (74017579396306) false = box27970_12_gram44_left := by decide +kernel

private def box27970_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_12_gram44_run0 0 0 1 11 (74017579396306) true).map Grid.toRows)
private def box27970_12_gram44_right : Option (Grid 12) := box27970_12_gram44_rightRows.map Grid.ofRows
private theorem box27970_12_gram44_right_eq : splitChild? row27970Orientation.signs box27970_12_gram44_run0 0 0 1 11 (74017579396306) true = box27970_12_gram44_right := by decide +kernel

private def box27970_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram44_left.bind (run row27970Orientation.signs 32 0xb09494a0a062a2b1b261ba90219092a6a1b4a062a2b1ba90a1b4a062a2b1ba90a1b4a062a2b1ba90a1b4a062a2b1ba90a1b4a062ba90a253a0625273a25360b2b261213073b875b492b4a194ba935273b78194b0325060b973b852b6a39575b471b496b395b365b39083a053b781b741534143b863b471b461b4ba5480b364b143b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_12_gram45_run0 : Option (Grid 12) := box27970_12_gram45_run0Rows.map Grid.ofRows
private theorem box27970_12_gram45_run0_eq : (box27970_12_gram44_left.bind (run row27970Orientation.signs 32 0xb09494a0a062a2b1b261ba90219092a6a1b4a062a2b1ba90a1b4a062a2b1ba90a1b4a062a2b1ba90a1b4a062a2b1ba90a1b4a062ba90a253a0625273a25360b2b261213073b875b492b4a194ba935273b78194b0325060b973b852b6a39575b471b496b395b365b39083a053b781b741534143b863b471b461b4ba5480b364b143b150b140b1b781b451b031)) = box27970_12_gram45_run0 := by decide +kernel

private def box27970_12_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram45_run0.bind (run row27970Orientation.signs 32 0xb09494a0a062a2b1b261ba90219092a6a1b4a062a2b1ba90a1b4a062a2b1ba90a1b4a062a2b1ba90a1b4a062a2b1ba90a1b4a062ba90a253a0625273a25360b2b261213073b875b492b4a194))).map Grid.toRows)
private def box27970_12_gram45_run32 : Option (Grid 12) := box27970_12_gram45_run32Rows.map Grid.ofRows
private theorem box27970_12_gram45_run32_eq : (box27970_12_gram45_run0.bind (run row27970Orientation.signs 32 0xb09494a0a062a2b1b261ba90219092a6a1b4a062a2b1ba90a1b4a062a2b1ba90a1b4a062a2b1ba90a1b4a062a2b1ba90a1b4a062ba90a253a0625273a25360b2b261213073b875b492b4a194)) = box27970_12_gram45_run32 := by decide +kernel

private def box27970_12_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram45_run32.bind (run row27970Orientation.signs 6 0xb09494a0a062a2b1b261ba90))).map Grid.toRows)
private def box27970_12_gram45_run64 : Option (Grid 12) := box27970_12_gram45_run64Rows.map Grid.ofRows
private theorem box27970_12_gram45_run64_eq : (box27970_12_gram45_run32.bind (run row27970Orientation.signs 6 0xb09494a0a062a2b1b261ba90)) = box27970_12_gram45_run64 := by decide +kernel

private theorem box27970_12_gram45_run : box27970_12_gram44_left.bind (run row27970Orientation.signs 70 0xb09494a0a062a2b1b261ba90219092a6a1b4a062a2b1ba90a1b4a062a2b1ba90a1b4a062a2b1ba90a1b4a062a2b1ba90a1b4a062ba90a253a0625273a25360b2b261213073b875b492b4a194ba935273b78194b0325060b973b852b6a39575b471b496b395b365b39083a053b781b741534143b863b471b461b4ba5480b364b143b150b140b1b781b451b031) = box27970_12_gram45_run64 :=
  run_from_eq row27970Orientation.signs 32 38 0xb09494a0a062a2b1b261ba90219092a6a1b4a062a2b1ba90a1b4a062a2b1ba90a1b4a062a2b1ba90a1b4a062a2b1ba90a1b4a062ba90a253a0625273a25360b2b261213073b875b492b4a194ba935273b78194b0325060b973b852b6a39575b471b496b395b365b39083a053b781b741534143b863b471b461b4ba5480b364b143b150b140b1b781b451b031 box27970_12_gram45_run0_eq (run_from_eq row27970Orientation.signs 32 6 0xb09494a0a062a2b1b261ba90219092a6a1b4a062a2b1ba90a1b4a062a2b1ba90a1b4a062a2b1ba90a1b4a062a2b1ba90a1b4a062ba90a253a0625273a25360b2b261213073b875b492b4a194 box27970_12_gram45_run32_eq (box27970_12_gram45_run64_eq))

def box27970_12_gram45 : Tree 12 := .close 70 0xb09494a0a062a2b1b261ba90219092a6a1b4a062a2b1ba90a1b4a062a2b1ba90a1b4a062a2b1ba90a1b4a062a2b1ba90a1b4a062ba90a253a0625273a25360b2b261213073b875b492b4a194ba935273b78194b0325060b973b852b6a39575b471b496b395b365b39083a053b781b741534143b863b471b461b4ba5480b364b143b150b140b1b781b451b031
private theorem box27970_12_gram45_checked : box27970_12_gram45.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram44_left = true :=
  Tree.checkToFrom_close_eq box27970_12_gram45_run (by decide +kernel)

private def box27970_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_12_gram44_right.bind (run row27970Orientation.signs 24 0x90a4a06294b09083a253605360b2534140313250a3b943b8528775b465b4b274ba5464b380b343b150b1b781b451b031))).map Grid.toRows)
private def box27970_12_gram46_run0 : Option (Grid 12) := box27970_12_gram46_run0Rows.map Grid.ofRows
private theorem box27970_12_gram46_run0_eq : (box27970_12_gram44_right.bind (run row27970Orientation.signs 24 0x90a4a06294b09083a253605360b2534140313250a3b943b8528775b465b4b274ba5464b380b343b150b1b781b451b031)) = box27970_12_gram46_run0 := by decide +kernel

private theorem box27970_12_gram46_run : box27970_12_gram44_right.bind (run row27970Orientation.signs 24 0x90a4a06294b09083a253605360b2534140313250a3b943b8528775b465b4b274ba5464b380b343b150b1b781b451b031) = box27970_12_gram46_run0 :=
  box27970_12_gram46_run0_eq

def box27970_12_gram46 : Tree 12 := .close 24 0x90a4a06294b09083a253605360b2534140313250a3b943b8528775b465b4b274ba5464b380b343b150b1b781b451b031
private theorem box27970_12_gram46_checked : box27970_12_gram46.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram44_right = true :=
  Tree.checkToFrom_close_eq box27970_12_gram46_run (by decide +kernel)

def box27970_12_gram44 : Tree 12 := .split 9 0x52b665b361b363b98593968398b391b3b083 1 11 (74017579396306) box27970_12_gram45 box27970_12_gram46
private theorem box27970_12_gram44_checked : box27970_12_gram44.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram42_right = true :=
  Tree.checkToFrom_split_eq box27970_12_gram44_run box27970_12_gram44_left_eq box27970_12_gram44_right_eq box27970_12_gram45_checked box27970_12_gram46_checked

def box27970_12_gram42 : Tree 12 := .split 19 0x80b4b08363b9a39580b4a09352735341b041403173b843b875b463b461b484b143b1b451b031 3 11 (-128964504984311) box27970_12_gram43 box27970_12_gram44
private theorem box27970_12_gram42_checked : box27970_12_gram42.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram34_right = true :=
  Tree.checkToFrom_split_eq box27970_12_gram42_run box27970_12_gram42_left_eq box27970_12_gram42_right_eq box27970_12_gram43_checked box27970_12_gram44_checked

def box27970_12_gram34 : Tree 12 := .split 1 0x98b3 1 11 (67241948266042) box27970_12_gram35 box27970_12_gram42
private theorem box27970_12_gram34_checked : box27970_12_gram34.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram32_right = true :=
  Tree.checkToFrom_split_eq box27970_12_gram34_run box27970_12_gram34_left_eq box27970_12_gram34_right_eq box27970_12_gram35_checked box27970_12_gram42_checked

def box27970_12_gram32 : Tree 12 := .split 4 0x75b484b1b781b451 3 11 (-140339654262072) box27970_12_gram33 box27970_12_gram34
theorem box27970_12_gram32_checked : box27970_12_gram32.checkToFrom row27970Orientation.signs (fun _ => false) box27970_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box27970_12_gram32_run box27970_12_gram32_left_eq box27970_12_gram32_right_eq box27970_12_gram33_checked box27970_12_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
