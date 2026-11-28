module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box10.Bounds

/-! # Gram checks for row 27970 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram12_right.bind (run row27970Orientation.signs 1 0xb451))).map Grid.toRows)
private def box27970_10_gram30_run0 : Option (Grid 12) := box27970_10_gram30_run0Rows.map Grid.ofRows
private theorem box27970_10_gram30_run0_eq : (box27970_10_gram12_right.bind (run row27970Orientation.signs 1 0xb451)) = box27970_10_gram30_run0 := by decide +kernel

private theorem box27970_10_gram30_run : box27970_10_gram12_right.bind (run row27970Orientation.signs 1 0xb451) = box27970_10_gram30_run0 :=
  box27970_10_gram30_run0_eq

private def box27970_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram30_run0 0 0 3 11 (-139059443395828) false).map Grid.toRows)
private def box27970_10_gram30_left : Option (Grid 12) := box27970_10_gram30_leftRows.map Grid.ofRows
private theorem box27970_10_gram30_left_eq : splitChild? row27970Orientation.signs box27970_10_gram30_run0 0 0 3 11 (-139059443395828) false = box27970_10_gram30_left := by decide +kernel

private def box27970_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram30_run0 0 0 3 11 (-139059443395828) true).map Grid.toRows)
private def box27970_10_gram30_right : Option (Grid 12) := box27970_10_gram30_rightRows.map Grid.ofRows
private theorem box27970_10_gram30_right_eq : splitChild? row27970Orientation.signs box27970_10_gram30_run0 0 0 3 11 (-139059443395828) true = box27970_10_gram30_right := by decide +kernel

private def box27970_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram30_left.bind (run row27970Orientation.signs 29 0x73b852b6a39575b498b365b361b3b781b341534163b98193968363b943b863b498b391b39683b08343b18091b34163b943b863b498b391b343b1))).map Grid.toRows)
private def box27970_10_gram31_run0 : Option (Grid 12) := box27970_10_gram31_run0Rows.map Grid.ofRows
private theorem box27970_10_gram31_run0_eq : (box27970_10_gram30_left.bind (run row27970Orientation.signs 29 0x73b852b6a39575b498b365b361b3b781b341534163b98193968363b943b863b498b391b39683b08343b18091b34163b943b863b498b391b343b1)) = box27970_10_gram31_run0 := by decide +kernel

private theorem box27970_10_gram31_run : box27970_10_gram30_left.bind (run row27970Orientation.signs 29 0x73b852b6a39575b498b365b361b3b781b341534163b98193968363b943b863b498b391b39683b08343b18091b34163b943b863b498b391b343b1) = box27970_10_gram31_run0 :=
  box27970_10_gram31_run0_eq

private def box27970_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram31_run0 0 0 1 11 (66892972559672) false).map Grid.toRows)
private def box27970_10_gram31_left : Option (Grid 12) := box27970_10_gram31_leftRows.map Grid.ofRows
private theorem box27970_10_gram31_left_eq : splitChild? row27970Orientation.signs box27970_10_gram31_run0 0 0 1 11 (66892972559672) false = box27970_10_gram31_left := by decide +kernel

private def box27970_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram31_run0 0 0 1 11 (66892972559672) true).map Grid.toRows)
private def box27970_10_gram31_right : Option (Grid 12) := box27970_10_gram31_rightRows.map Grid.ofRows
private theorem box27970_10_gram31_right_eq : splitChild? row27970Orientation.signs box27970_10_gram31_run0 0 0 1 11 (66892972559672) true = box27970_10_gram31_right := by decide +kernel

private def box27970_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram31_left.bind (run row27970Orientation.signs 32 0x9281827182309130213032b921b692a690a496b361b381939083a2539253a06240b19281b261803194b094a02190325092302130a3b963b960b952b692a661b498b396b365b391b361b3819396839183b08390835273ba63a253a05360b2a06264b150b140b1b261b34153413250213063b952b6a39563b498b365b391b361b380b39683b08360835273a25360b243b1b261b341534194b0325043b875b463b461b4527375b184b164b143b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_10_gram32_run0 : Option (Grid 12) := box27970_10_gram32_run0Rows.map Grid.ofRows
private theorem box27970_10_gram32_run0_eq : (box27970_10_gram31_left.bind (run row27970Orientation.signs 32 0x9281827182309130213032b921b692a690a496b361b381939083a2539253a06240b19281b261803194b094a02190325092302130a3b963b960b952b692a661b498b396b365b391b361b3819396839183b08390835273ba63a253a05360b2a06264b150b140b1b261b34153413250213063b952b6a39563b498b365b391b361b380b39683b08360835273a25360b243b1b261b341534194b0325043b875b463b461b4527375b184b164b143b150b140b1b781b451b031)) = box27970_10_gram32_run0 := by decide +kernel

private def box27970_10_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram32_run0.bind (run row27970Orientation.signs 32 0x9281827182309130213032b921b692a690a496b361b381939083a2539253a06240b19281b261803194b094a02190325092302130a3b963b960b952b692a661b498b396b365b391b361b3819396839183b08390835273ba63a253a05360b2a06264b150b140b1b261b34153413250213063b952b6a395))).map Grid.toRows)
private def box27970_10_gram32_run32 : Option (Grid 12) := box27970_10_gram32_run32Rows.map Grid.ofRows
private theorem box27970_10_gram32_run32_eq : (box27970_10_gram32_run0.bind (run row27970Orientation.signs 32 0x9281827182309130213032b921b692a690a496b361b381939083a2539253a06240b19281b261803194b094a02190325092302130a3b963b960b952b692a661b498b396b365b391b361b3819396839183b08390835273ba63a253a05360b2a06264b150b140b1b261b34153413250213063b952b6a395)) = box27970_10_gram32_run32 := by decide +kernel

private def box27970_10_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram32_run32.bind (run row27970Orientation.signs 27 0x9281827182309130213032b921b692a690a496b361b381939083a2539253a06240b19281b261803194b094a02190325092302130a3b9))).map Grid.toRows)
private def box27970_10_gram32_run64 : Option (Grid 12) := box27970_10_gram32_run64Rows.map Grid.ofRows
private theorem box27970_10_gram32_run64_eq : (box27970_10_gram32_run32.bind (run row27970Orientation.signs 27 0x9281827182309130213032b921b692a690a496b361b381939083a2539253a06240b19281b261803194b094a02190325092302130a3b9)) = box27970_10_gram32_run64 := by decide +kernel

private theorem box27970_10_gram32_run : box27970_10_gram31_left.bind (run row27970Orientation.signs 91 0x9281827182309130213032b921b692a690a496b361b381939083a2539253a06240b19281b261803194b094a02190325092302130a3b963b960b952b692a661b498b396b365b391b361b3819396839183b08390835273ba63a253a05360b2a06264b150b140b1b261b34153413250213063b952b6a39563b498b365b391b361b380b39683b08360835273a25360b243b1b261b341534194b0325043b875b463b461b4527375b184b164b143b150b140b1b781b451b031) = box27970_10_gram32_run64 :=
  run_from_eq row27970Orientation.signs 32 59 0x9281827182309130213032b921b692a690a496b361b381939083a2539253a06240b19281b261803194b094a02190325092302130a3b963b960b952b692a661b498b396b365b391b361b3819396839183b08390835273ba63a253a05360b2a06264b150b140b1b261b34153413250213063b952b6a39563b498b365b391b361b380b39683b08360835273a25360b243b1b261b341534194b0325043b875b463b461b4527375b184b164b143b150b140b1b781b451b031 box27970_10_gram32_run0_eq (run_from_eq row27970Orientation.signs 32 27 0x9281827182309130213032b921b692a690a496b361b381939083a2539253a06240b19281b261803194b094a02190325092302130a3b963b960b952b692a661b498b396b365b391b361b3819396839183b08390835273ba63a253a05360b2a06264b150b140b1b261b34153413250213063b952b6a395 box27970_10_gram32_run32_eq (box27970_10_gram32_run64_eq))

def box27970_10_gram32 : Tree 12 := .close 91 0x9281827182309130213032b921b692a690a496b361b381939083a2539253a06240b19281b261803194b094a02190325092302130a3b963b960b952b692a661b498b396b365b391b361b3819396839183b08390835273ba63a253a05360b2a06264b150b140b1b261b34153413250213063b952b6a39563b498b365b391b361b380b39683b08360835273a25360b243b1b261b341534194b0325043b875b463b461b4527375b184b164b143b150b140b1b781b451b031
private theorem box27970_10_gram32_checked : box27970_10_gram32.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram31_left = true :=
  Tree.checkToFrom_close_eq box27970_10_gram32_run (by decide +kernel)

private def box27970_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram31_right.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_10_gram33_run0 : Option (Grid 12) := box27970_10_gram33_run0Rows.map Grid.ofRows
private theorem box27970_10_gram33_run0_eq : (box27970_10_gram31_right.bind (run row27970Orientation.signs 1 0xb031)) = box27970_10_gram33_run0 := by decide +kernel

private theorem box27970_10_gram33_run : box27970_10_gram31_right.bind (run row27970Orientation.signs 1 0xb031) = box27970_10_gram33_run0 :=
  box27970_10_gram33_run0_eq

def box27970_10_gram33 : Tree 12 := .close 1 0xb031
private theorem box27970_10_gram33_checked : box27970_10_gram33.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box27970_10_gram33_run (by decide +kernel)

def box27970_10_gram31 : Tree 12 := .split 29 0x73b852b6a39575b498b365b361b3b781b341534163b98193968363b943b863b498b391b39683b08343b18091b34163b943b863b498b391b343b1 1 11 (66892972559672) box27970_10_gram32 box27970_10_gram33
private theorem box27970_10_gram31_checked : box27970_10_gram31.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram30_left = true :=
  Tree.checkToFrom_split_eq box27970_10_gram31_run box27970_10_gram31_left_eq box27970_10_gram31_right_eq box27970_10_gram32_checked box27970_10_gram33_checked

private def box27970_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram30_right.bind (run row27970Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27970_10_gram34_run0 : Option (Grid 12) := box27970_10_gram34_run0Rows.map Grid.ofRows
private theorem box27970_10_gram34_run0_eq : (box27970_10_gram30_right.bind (run row27970Orientation.signs 1 0x98b3)) = box27970_10_gram34_run0 := by decide +kernel

private theorem box27970_10_gram34_run : box27970_10_gram30_right.bind (run row27970Orientation.signs 1 0x98b3) = box27970_10_gram34_run0 :=
  box27970_10_gram34_run0_eq

private def box27970_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram34_run0 0 0 1 11 (66892972559672) false).map Grid.toRows)
private def box27970_10_gram34_left : Option (Grid 12) := box27970_10_gram34_leftRows.map Grid.ofRows
private theorem box27970_10_gram34_left_eq : splitChild? row27970Orientation.signs box27970_10_gram34_run0 0 0 1 11 (66892972559672) false = box27970_10_gram34_left := by decide +kernel

private def box27970_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram34_run0 0 0 1 11 (66892972559672) true).map Grid.toRows)
private def box27970_10_gram34_right : Option (Grid 12) := box27970_10_gram34_rightRows.map Grid.ofRows
private theorem box27970_10_gram34_right_eq : splitChild? row27970Orientation.signs box27970_10_gram34_run0 0 0 1 11 (66892972559672) true = box27970_10_gram34_right := by decide +kernel

private def box27970_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram34_left.bind (run row27970Orientation.signs 2 0x75b4b451))).map Grid.toRows)
private def box27970_10_gram35_run0 : Option (Grid 12) := box27970_10_gram35_run0Rows.map Grid.ofRows
private theorem box27970_10_gram35_run0_eq : (box27970_10_gram34_left.bind (run row27970Orientation.signs 2 0x75b4b451)) = box27970_10_gram35_run0 := by decide +kernel

private theorem box27970_10_gram35_run : box27970_10_gram34_left.bind (run row27970Orientation.signs 2 0x75b4b451) = box27970_10_gram35_run0 :=
  box27970_10_gram35_run0_eq

private def box27970_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram35_run0 0 0 3 11 (-127594070942670) false).map Grid.toRows)
private def box27970_10_gram35_left : Option (Grid 12) := box27970_10_gram35_leftRows.map Grid.ofRows
private theorem box27970_10_gram35_left_eq : splitChild? row27970Orientation.signs box27970_10_gram35_run0 0 0 3 11 (-127594070942670) false = box27970_10_gram35_left := by decide +kernel

private def box27970_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram35_run0 0 0 3 11 (-127594070942670) true).map Grid.toRows)
private def box27970_10_gram35_right : Option (Grid 12) := box27970_10_gram35_rightRows.map Grid.ofRows
private theorem box27970_10_gram35_right_eq : splitChild? row27970Orientation.signs box27970_10_gram35_run0 0 0 3 11 (-127594070942670) true = box27970_10_gram35_right := by decide +kernel

private def box27970_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram35_left.bind (run row27970Orientation.signs 14 0x52b665b361b363b9859396839183b083809163b963b498b391b343b1))).map Grid.toRows)
private def box27970_10_gram36_run0 : Option (Grid 12) := box27970_10_gram36_run0Rows.map Grid.ofRows
private theorem box27970_10_gram36_run0_eq : (box27970_10_gram35_left.bind (run row27970Orientation.signs 14 0x52b665b361b363b9859396839183b083809163b963b498b391b343b1)) = box27970_10_gram36_run0 := by decide +kernel

private theorem box27970_10_gram36_run : box27970_10_gram35_left.bind (run row27970Orientation.signs 14 0x52b665b361b363b9859396839183b083809163b963b498b391b343b1) = box27970_10_gram36_run0 :=
  box27970_10_gram36_run0_eq

private def box27970_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram36_run0 0 0 1 11 (59811763610435) false).map Grid.toRows)
private def box27970_10_gram36_left : Option (Grid 12) := box27970_10_gram36_leftRows.map Grid.ofRows
private theorem box27970_10_gram36_left_eq : splitChild? row27970Orientation.signs box27970_10_gram36_run0 0 0 1 11 (59811763610435) false = box27970_10_gram36_left := by decide +kernel

private def box27970_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram36_run0 0 0 1 11 (59811763610435) true).map Grid.toRows)
private def box27970_10_gram36_right : Option (Grid 12) := box27970_10_gram36_rightRows.map Grid.ofRows
private theorem box27970_10_gram36_right_eq : splitChild? row27970Orientation.signs box27970_10_gram36_run0 0 0 1 11 (59811763610435) true = box27970_10_gram36_right := by decide +kernel

private def box27970_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram36_left.bind (run row27970Orientation.signs 32 0x90a4a062a25360b2b26194b052b021b03250a3b960b952b6ba7465b361b390835273a791b7819781b261534191b021b063b973b871b480b497a4a1949683908384b143b1b781b26194b0a7404310a09563b471b461b480b470b481b39083a05364b143b180b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_10_gram37_run0 : Option (Grid 12) := box27970_10_gram37_run0Rows.map Grid.ofRows
private theorem box27970_10_gram37_run0_eq : (box27970_10_gram36_left.bind (run row27970Orientation.signs 32 0x90a4a062a25360b2b26194b052b021b03250a3b960b952b6ba7465b361b390835273a791b7819781b261534191b021b063b973b871b480b497a4a1949683908384b143b1b781b26194b0a7404310a09563b471b461b480b470b481b39083a05364b143b180b150b140b1b781b451b031)) = box27970_10_gram37_run0 := by decide +kernel

private def box27970_10_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram37_run0.bind (run row27970Orientation.signs 24 0x90a4a062a25360b2b26194b052b021b03250a3b960b952b6ba7465b361b390835273a791b7819781b261534191b021b0))).map Grid.toRows)
private def box27970_10_gram37_run32 : Option (Grid 12) := box27970_10_gram37_run32Rows.map Grid.ofRows
private theorem box27970_10_gram37_run32_eq : (box27970_10_gram37_run0.bind (run row27970Orientation.signs 24 0x90a4a062a25360b2b26194b052b021b03250a3b960b952b6ba7465b361b390835273a791b7819781b261534191b021b0)) = box27970_10_gram37_run32 := by decide +kernel

private theorem box27970_10_gram37_run : box27970_10_gram36_left.bind (run row27970Orientation.signs 56 0x90a4a062a25360b2b26194b052b021b03250a3b960b952b6ba7465b361b390835273a791b7819781b261534191b021b063b973b871b480b497a4a1949683908384b143b1b781b26194b0a7404310a09563b471b461b480b470b481b39083a05364b143b180b150b140b1b781b451b031) = box27970_10_gram37_run32 :=
  run_from_eq row27970Orientation.signs 32 24 0x90a4a062a25360b2b26194b052b021b03250a3b960b952b6ba7465b361b390835273a791b7819781b261534191b021b063b973b871b480b497a4a1949683908384b143b1b781b26194b0a7404310a09563b471b461b480b470b481b39083a05364b143b180b150b140b1b781b451b031 box27970_10_gram37_run0_eq (box27970_10_gram37_run32_eq)

def box27970_10_gram37 : Tree 12 := .close 56 0x90a4a062a25360b2b26194b052b021b03250a3b960b952b6ba7465b361b390835273a791b7819781b261534191b021b063b973b871b480b497a4a1949683908384b143b1b781b26194b0a7404310a09563b471b461b480b470b481b39083a05364b143b180b150b140b1b781b451b031
private theorem box27970_10_gram37_checked : box27970_10_gram37.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram36_left = true :=
  Tree.checkToFrom_close_eq box27970_10_gram37_run (by decide +kernel)

private def box27970_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram36_right.bind (run row27970Orientation.signs 32 0x90a4a062a2b1b26194a0ba902190ba40923060b992a6a19496b361b3a25360b2a062b26194b03250213063b960b952b6a39561b496b365b3968390835273a25360b264b150b140b1b26153413250a3b973b843b8528775b463b461b4ba5491b361b380b3b083a05364b143b180b150b1b781b451b031))).map Grid.toRows)
private def box27970_10_gram38_run0 : Option (Grid 12) := box27970_10_gram38_run0Rows.map Grid.ofRows
private theorem box27970_10_gram38_run0_eq : (box27970_10_gram36_right.bind (run row27970Orientation.signs 32 0x90a4a062a2b1b26194a0ba902190ba40923060b992a6a19496b361b3a25360b2a062b26194b03250213063b960b952b6a39561b496b365b3968390835273a25360b264b150b140b1b26153413250a3b973b843b8528775b463b461b4ba5491b361b380b3b083a05364b143b180b150b1b781b451b031)) = box27970_10_gram38_run0 := by decide +kernel

private def box27970_10_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram38_run0.bind (run row27970Orientation.signs 27 0x90a4a062a2b1b26194a0ba902190ba40923060b992a6a19496b361b3a25360b2a062b26194b03250213063b960b952b6a39561b496b3))).map Grid.toRows)
private def box27970_10_gram38_run32 : Option (Grid 12) := box27970_10_gram38_run32Rows.map Grid.ofRows
private theorem box27970_10_gram38_run32_eq : (box27970_10_gram38_run0.bind (run row27970Orientation.signs 27 0x90a4a062a2b1b26194a0ba902190ba40923060b992a6a19496b361b3a25360b2a062b26194b03250213063b960b952b6a39561b496b3)) = box27970_10_gram38_run32 := by decide +kernel

private theorem box27970_10_gram38_run : box27970_10_gram36_right.bind (run row27970Orientation.signs 59 0x90a4a062a2b1b26194a0ba902190ba40923060b992a6a19496b361b3a25360b2a062b26194b03250213063b960b952b6a39561b496b365b3968390835273a25360b264b150b140b1b26153413250a3b973b843b8528775b463b461b4ba5491b361b380b3b083a05364b143b180b150b1b781b451b031) = box27970_10_gram38_run32 :=
  run_from_eq row27970Orientation.signs 32 27 0x90a4a062a2b1b26194a0ba902190ba40923060b992a6a19496b361b3a25360b2a062b26194b03250213063b960b952b6a39561b496b365b3968390835273a25360b264b150b140b1b26153413250a3b973b843b8528775b463b461b4ba5491b361b380b3b083a05364b143b180b150b1b781b451b031 box27970_10_gram38_run0_eq (box27970_10_gram38_run32_eq)

def box27970_10_gram38 : Tree 12 := .close 59 0x90a4a062a2b1b26194a0ba902190ba40923060b992a6a19496b361b3a25360b2a062b26194b03250213063b960b952b6a39561b496b365b3968390835273a25360b264b150b140b1b26153413250a3b973b843b8528775b463b461b4ba5491b361b380b3b083a05364b143b180b150b1b781b451b031
private theorem box27970_10_gram38_checked : box27970_10_gram38.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram36_right = true :=
  Tree.checkToFrom_close_eq box27970_10_gram38_run (by decide +kernel)

def box27970_10_gram36 : Tree 12 := .split 14 0x52b665b361b363b9859396839183b083809163b963b498b391b343b1 1 11 (59811763610435) box27970_10_gram37 box27970_10_gram38
private theorem box27970_10_gram36_checked : box27970_10_gram36.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram35_left = true :=
  Tree.checkToFrom_split_eq box27970_10_gram36_run box27970_10_gram36_left_eq box27970_10_gram36_right_eq box27970_10_gram37_checked box27970_10_gram38_checked

private def box27970_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram35_right.bind (run row27970Orientation.signs 32 0xa3b932b992b6b2a671b4ba74a253a053b7819281b271827152b021b0a740a3b9b2a692a6ba74a253a05352b0a740a3b997b8b2a6ba74a253a0533270a740a3b971b470b4ba745273a05375b152b1b7813270a740a3b973b871b470b4ba74a053b781a740a3b971b470b4ba74a053b781a740a3b971b470b4ba74b781a74071b470b4b781a09571b49083a05380b1b78195b3819350b140b15341b03163b991b39683b04343b163b943b891b863b498b381b3b08343b1))).map Grid.toRows)
private def box27970_10_gram39_run0 : Option (Grid 12) := box27970_10_gram39_run0Rows.map Grid.ofRows
private theorem box27970_10_gram39_run0_eq : (box27970_10_gram35_right.bind (run row27970Orientation.signs 32 0xa3b932b992b6b2a671b4ba74a253a053b7819281b271827152b021b0a740a3b9b2a692a6ba74a253a05352b0a740a3b997b8b2a6ba74a253a0533270a740a3b971b470b4ba745273a05375b152b1b7813270a740a3b973b871b470b4ba74a053b781a740a3b971b470b4ba74a053b781a740a3b971b470b4ba74b781a74071b470b4b781a09571b49083a05380b1b78195b3819350b140b15341b03163b991b39683b04343b163b943b891b863b498b381b3b08343b1)) = box27970_10_gram39_run0 := by decide +kernel

private def box27970_10_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram39_run0.bind (run row27970Orientation.signs 32 0xa3b932b992b6b2a671b4ba74a253a053b7819281b271827152b021b0a740a3b9b2a692a6ba74a253a05352b0a740a3b997b8b2a6ba74a253a0533270a740a3b971b470b4ba745273a05375b152b1b7813270a740a3b973b871b470b4ba74a053b781a740a3b971b470b4ba74a053b781a740a3b971b4))).map Grid.toRows)
private def box27970_10_gram39_run32 : Option (Grid 12) := box27970_10_gram39_run32Rows.map Grid.ofRows
private theorem box27970_10_gram39_run32_eq : (box27970_10_gram39_run0.bind (run row27970Orientation.signs 32 0xa3b932b992b6b2a671b4ba74a253a053b7819281b271827152b021b0a740a3b9b2a692a6ba74a253a05352b0a740a3b997b8b2a6ba74a253a0533270a740a3b971b470b4ba745273a05375b152b1b7813270a740a3b973b871b470b4ba74a053b781a740a3b971b470b4ba74a053b781a740a3b971b4)) = box27970_10_gram39_run32 := by decide +kernel

private def box27970_10_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram39_run32.bind (run row27970Orientation.signs 27 0xa3b932b992b6b2a671b4ba74a253a053b7819281b271827152b021b0a740a3b9b2a692a6ba74a253a05352b0a740a3b997b8b2a6ba74))).map Grid.toRows)
private def box27970_10_gram39_run64 : Option (Grid 12) := box27970_10_gram39_run64Rows.map Grid.ofRows
private theorem box27970_10_gram39_run64_eq : (box27970_10_gram39_run32.bind (run row27970Orientation.signs 27 0xa3b932b992b6b2a671b4ba74a253a053b7819281b271827152b021b0a740a3b9b2a692a6ba74a253a05352b0a740a3b997b8b2a6ba74)) = box27970_10_gram39_run64 := by decide +kernel

private theorem box27970_10_gram39_run : box27970_10_gram35_right.bind (run row27970Orientation.signs 91 0xa3b932b992b6b2a671b4ba74a253a053b7819281b271827152b021b0a740a3b9b2a692a6ba74a253a05352b0a740a3b997b8b2a6ba74a253a0533270a740a3b971b470b4ba745273a05375b152b1b7813270a740a3b973b871b470b4ba74a053b781a740a3b971b470b4ba74a053b781a740a3b971b470b4ba74b781a74071b470b4b781a09571b49083a05380b1b78195b3819350b140b15341b03163b991b39683b04343b163b943b891b863b498b381b3b08343b1) = box27970_10_gram39_run64 :=
  run_from_eq row27970Orientation.signs 32 59 0xa3b932b992b6b2a671b4ba74a253a053b7819281b271827152b021b0a740a3b9b2a692a6ba74a253a05352b0a740a3b997b8b2a6ba74a253a0533270a740a3b971b470b4ba745273a05375b152b1b7813270a740a3b973b871b470b4ba74a053b781a740a3b971b470b4ba74a053b781a740a3b971b470b4ba74b781a74071b470b4b781a09571b49083a05380b1b78195b3819350b140b15341b03163b991b39683b04343b163b943b891b863b498b381b3b08343b1 box27970_10_gram39_run0_eq (run_from_eq row27970Orientation.signs 32 27 0xa3b932b992b6b2a671b4ba74a253a053b7819281b271827152b021b0a740a3b9b2a692a6ba74a253a05352b0a740a3b997b8b2a6ba74a253a0533270a740a3b971b470b4ba745273a05375b152b1b7813270a740a3b973b871b470b4ba74a053b781a740a3b971b470b4ba74a053b781a740a3b971b4 box27970_10_gram39_run32_eq (box27970_10_gram39_run64_eq))

private def box27970_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram39_run64 0 0 1 11 (59811763610435) false).map Grid.toRows)
private def box27970_10_gram39_left : Option (Grid 12) := box27970_10_gram39_leftRows.map Grid.ofRows
private theorem box27970_10_gram39_left_eq : splitChild? row27970Orientation.signs box27970_10_gram39_run64 0 0 1 11 (59811763610435) false = box27970_10_gram39_left := by decide +kernel

private def box27970_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram39_run64 0 0 1 11 (59811763610435) true).map Grid.toRows)
private def box27970_10_gram39_right : Option (Grid 12) := box27970_10_gram39_rightRows.map Grid.ofRows
private theorem box27970_10_gram39_right_eq : splitChild? row27970Orientation.signs box27970_10_gram39_run64 0 0 1 11 (59811763610435) true = box27970_10_gram39_right := by decide +kernel

private def box27970_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram39_left.bind (run row27970Orientation.signs 19 0xb0a6ba74a7536053ba43a04365b260b275b153b143b152b1b781b2818271b451b03121b05290))).map Grid.toRows)
private def box27970_10_gram40_run0 : Option (Grid 12) := box27970_10_gram40_run0Rows.map Grid.ofRows
private theorem box27970_10_gram40_run0_eq : (box27970_10_gram39_left.bind (run row27970Orientation.signs 19 0xb0a6ba74a7536053ba43a04365b260b275b153b143b152b1b781b2818271b451b03121b05290)) = box27970_10_gram40_run0 := by decide +kernel

private theorem box27970_10_gram40_run : box27970_10_gram39_left.bind (run row27970Orientation.signs 19 0xb0a6ba74a7536053ba43a04365b260b275b153b143b152b1b781b2818271b451b03121b05290) = box27970_10_gram40_run0 :=
  box27970_10_gram40_run0_eq

def box27970_10_gram40 : Tree 12 := .close 19 0xb0a6ba74a7536053ba43a04365b260b275b153b143b152b1b781b2818271b451b03121b05290
private theorem box27970_10_gram40_checked : box27970_10_gram40.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram39_left = true :=
  Tree.checkToFrom_close_eq box27970_10_gram40_run (by decide +kernel)

private def box27970_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram39_right.bind (run row27970Orientation.signs 14 0xa2b6ba74a25353b152b1a7919781b271b451972121b05290a1403210))).map Grid.toRows)
private def box27970_10_gram41_run0 : Option (Grid 12) := box27970_10_gram41_run0Rows.map Grid.ofRows
private theorem box27970_10_gram41_run0_eq : (box27970_10_gram39_right.bind (run row27970Orientation.signs 14 0xa2b6ba74a25353b152b1a7919781b271b451972121b05290a1403210)) = box27970_10_gram41_run0 := by decide +kernel

private theorem box27970_10_gram41_run : box27970_10_gram39_right.bind (run row27970Orientation.signs 14 0xa2b6ba74a25353b152b1a7919781b271b451972121b05290a1403210) = box27970_10_gram41_run0 :=
  box27970_10_gram41_run0_eq

def box27970_10_gram41 : Tree 12 := .close 14 0xa2b6ba74a25353b152b1a7919781b271b451972121b05290a1403210
private theorem box27970_10_gram41_checked : box27970_10_gram41.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram39_right = true :=
  Tree.checkToFrom_close_eq box27970_10_gram41_run (by decide +kernel)

def box27970_10_gram39 : Tree 12 := .split 91 0xa3b932b992b6b2a671b4ba74a253a053b7819281b271827152b021b0a740a3b9b2a692a6ba74a253a05352b0a740a3b997b8b2a6ba74a253a0533270a740a3b971b470b4ba745273a05375b152b1b7813270a740a3b973b871b470b4ba74a053b781a740a3b971b470b4ba74a053b781a740a3b971b470b4ba74b781a74071b470b4b781a09571b49083a05380b1b78195b3819350b140b15341b03163b991b39683b04343b163b943b891b863b498b381b3b08343b1 1 11 (59811763610435) box27970_10_gram40 box27970_10_gram41
private theorem box27970_10_gram39_checked : box27970_10_gram39.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram35_right = true :=
  Tree.checkToFrom_split_eq box27970_10_gram39_run box27970_10_gram39_left_eq box27970_10_gram39_right_eq box27970_10_gram40_checked box27970_10_gram41_checked

def box27970_10_gram35 : Tree 12 := .split 2 0x75b4b451 3 11 (-127594070942670) box27970_10_gram36 box27970_10_gram39
private theorem box27970_10_gram35_checked : box27970_10_gram35.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram34_left = true :=
  Tree.checkToFrom_split_eq box27970_10_gram35_run box27970_10_gram35_left_eq box27970_10_gram35_right_eq box27970_10_gram36_checked box27970_10_gram39_checked

private def box27970_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram34_right.bind (run row27970Orientation.signs 14 0x827163b975b471b461b480b4b08363b480b484b143b1b781b451b031))).map Grid.toRows)
private def box27970_10_gram42_run0 : Option (Grid 12) := box27970_10_gram42_run0Rows.map Grid.ofRows
private theorem box27970_10_gram42_run0_eq : (box27970_10_gram34_right.bind (run row27970Orientation.signs 14 0x827163b975b471b461b480b4b08363b480b484b143b1b781b451b031)) = box27970_10_gram42_run0 := by decide +kernel

private theorem box27970_10_gram42_run : box27970_10_gram34_right.bind (run row27970Orientation.signs 14 0x827163b975b471b461b480b4b08363b480b484b143b1b781b451b031) = box27970_10_gram42_run0 :=
  box27970_10_gram42_run0_eq

private def box27970_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram42_run0 0 0 3 11 (-127594070942670) false).map Grid.toRows)
private def box27970_10_gram42_left : Option (Grid 12) := box27970_10_gram42_leftRows.map Grid.ofRows
private theorem box27970_10_gram42_left_eq : splitChild? row27970Orientation.signs box27970_10_gram42_run0 0 0 3 11 (-127594070942670) false = box27970_10_gram42_left := by decide +kernel

private def box27970_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram42_run0 0 0 3 11 (-127594070942670) true).map Grid.toRows)
private def box27970_10_gram42_right : Option (Grid 12) := box27970_10_gram42_rightRows.map Grid.ofRows
private theorem box27970_10_gram42_right_eq : splitChild? row27970Orientation.signs box27970_10_gram42_run0 0 0 3 11 (-127594070942670) true = box27970_10_gram42_right := by decide +kernel

private def box27970_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram42_left.bind (run row27970Orientation.signs 32 0x90a4a062a29121909250923060b952b692a6a19465b35273a25360b294b0325063b952b6a39596b365b3968391839083527350b15341403163b973b843b863b498b391b380b39683b08363b143b1b031))).map Grid.toRows)
private def box27970_10_gram43_run0 : Option (Grid 12) := box27970_10_gram43_run0Rows.map Grid.ofRows
private theorem box27970_10_gram43_run0_eq : (box27970_10_gram42_left.bind (run row27970Orientation.signs 32 0x90a4a062a29121909250923060b952b692a6a19465b35273a25360b294b0325063b952b6a39596b365b3968391839083527350b15341403163b973b843b863b498b391b380b39683b08363b143b1b031)) = box27970_10_gram43_run0 := by decide +kernel

private def box27970_10_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram43_run0.bind (run row27970Orientation.signs 8 0x90a4a062a29121909250923060b952b6))).map Grid.toRows)
private def box27970_10_gram43_run32 : Option (Grid 12) := box27970_10_gram43_run32Rows.map Grid.ofRows
private theorem box27970_10_gram43_run32_eq : (box27970_10_gram43_run0.bind (run row27970Orientation.signs 8 0x90a4a062a29121909250923060b952b6)) = box27970_10_gram43_run32 := by decide +kernel

private theorem box27970_10_gram43_run : box27970_10_gram42_left.bind (run row27970Orientation.signs 40 0x90a4a062a29121909250923060b952b692a6a19465b35273a25360b294b0325063b952b6a39596b365b3968391839083527350b15341403163b973b843b863b498b391b380b39683b08363b143b1b031) = box27970_10_gram43_run32 :=
  run_from_eq row27970Orientation.signs 32 8 0x90a4a062a29121909250923060b952b692a6a19465b35273a25360b294b0325063b952b6a39596b365b3968391839083527350b15341403163b973b843b863b498b391b380b39683b08363b143b1b031 box27970_10_gram43_run0_eq (box27970_10_gram43_run32_eq)

def box27970_10_gram43 : Tree 12 := .close 40 0x90a4a062a29121909250923060b952b692a6a19465b35273a25360b294b0325063b952b6a39596b365b3968391839083527350b15341403163b973b843b863b498b391b380b39683b08363b143b1b031
private theorem box27970_10_gram43_checked : box27970_10_gram43.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram42_left = true :=
  Tree.checkToFrom_close_eq box27970_10_gram43_run (by decide +kernel)

private def box27970_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram42_right.bind (run row27970Orientation.signs 11 0x52b665b3b08363b980b4859396835341403143b898b3))).map Grid.toRows)
private def box27970_10_gram44_run0 : Option (Grid 12) := box27970_10_gram44_run0Rows.map Grid.ofRows
private theorem box27970_10_gram44_run0_eq : (box27970_10_gram42_right.bind (run row27970Orientation.signs 11 0x52b665b3b08363b980b4859396835341403143b898b3)) = box27970_10_gram44_run0 := by decide +kernel

private theorem box27970_10_gram44_run : box27970_10_gram42_right.bind (run row27970Orientation.signs 11 0x52b665b3b08363b980b4859396835341403143b898b3) = box27970_10_gram44_run0 :=
  box27970_10_gram44_run0_eq

private def box27970_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram44_run0 0 0 1 11 (73974181508909) false).map Grid.toRows)
private def box27970_10_gram44_left : Option (Grid 12) := box27970_10_gram44_leftRows.map Grid.ofRows
private theorem box27970_10_gram44_left_eq : splitChild? row27970Orientation.signs box27970_10_gram44_run0 0 0 1 11 (73974181508909) false = box27970_10_gram44_left := by decide +kernel

private def box27970_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram44_run0 0 0 1 11 (73974181508909) true).map Grid.toRows)
private def box27970_10_gram44_right : Option (Grid 12) := box27970_10_gram44_rightRows.map Grid.ofRows
private theorem box27970_10_gram44_right_eq : splitChild? row27970Orientation.signs box27970_10_gram44_run0 0 0 1 11 (73974181508909) true = box27970_10_gram44_right := by decide +kernel

private def box27970_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram44_left.bind (run row27970Orientation.signs 27 0xa253b26161b4527364b173b875b461b340b1b78163b99683b08390835341a3b943b863b471b480b4ba5484b143b140b1b781b451b031))).map Grid.toRows)
private def box27970_10_gram45_run0 : Option (Grid 12) := box27970_10_gram45_run0Rows.map Grid.ofRows
private theorem box27970_10_gram45_run0_eq : (box27970_10_gram44_left.bind (run row27970Orientation.signs 27 0xa253b26161b4527364b173b875b461b340b1b78163b99683b08390835341a3b943b863b471b480b4ba5484b143b140b1b781b451b031)) = box27970_10_gram45_run0 := by decide +kernel

private theorem box27970_10_gram45_run : box27970_10_gram44_left.bind (run row27970Orientation.signs 27 0xa253b26161b4527364b173b875b461b340b1b78163b99683b08390835341a3b943b863b471b480b4ba5484b143b140b1b781b451b031) = box27970_10_gram45_run0 :=
  box27970_10_gram45_run0_eq

private def box27970_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram45_run0 0 0 3 11 (-121861384716091) false).map Grid.toRows)
private def box27970_10_gram45_left : Option (Grid 12) := box27970_10_gram45_leftRows.map Grid.ofRows
private theorem box27970_10_gram45_left_eq : splitChild? row27970Orientation.signs box27970_10_gram45_run0 0 0 3 11 (-121861384716091) false = box27970_10_gram45_left := by decide +kernel

private def box27970_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram45_run0 0 0 3 11 (-121861384716091) true).map Grid.toRows)
private def box27970_10_gram45_right : Option (Grid 12) := box27970_10_gram45_rightRows.map Grid.ofRows
private theorem box27970_10_gram45_right_eq : splitChild? row27970Orientation.signs box27970_10_gram45_run0 0 0 3 11 (-121861384716091) true = box27970_10_gram45_right := by decide +kernel

private def box27970_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram45_left.bind (run row27970Orientation.signs 32 0xa09490839072a062a2b170b1b291b781978192818271b26194b094a0ba9021909250ba40923060b992a697a4a19496b395b380b3819391839083a25360b2a06250b140b1b2615341b03194b0325063b960b943b852b6a395a09563b498b395b365b391b381b361b380b3b08360b243b150b1b031))).map Grid.toRows)
private def box27970_10_gram46_run0 : Option (Grid 12) := box27970_10_gram46_run0Rows.map Grid.ofRows
private theorem box27970_10_gram46_run0_eq : (box27970_10_gram45_left.bind (run row27970Orientation.signs 32 0xa09490839072a062a2b170b1b291b781978192818271b26194b094a0ba9021909250ba40923060b992a697a4a19496b395b380b3819391839083a25360b2a06250b140b1b2615341b03194b0325063b960b943b852b6a395a09563b498b395b365b391b381b361b380b3b08360b243b150b1b031)) = box27970_10_gram46_run0 := by decide +kernel

private def box27970_10_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram46_run0.bind (run row27970Orientation.signs 26 0xa09490839072a062a2b170b1b291b781978192818271b26194b094a0ba9021909250ba40923060b992a697a4a19496b395b380b3))).map Grid.toRows)
private def box27970_10_gram46_run32 : Option (Grid 12) := box27970_10_gram46_run32Rows.map Grid.ofRows
private theorem box27970_10_gram46_run32_eq : (box27970_10_gram46_run0.bind (run row27970Orientation.signs 26 0xa09490839072a062a2b170b1b291b781978192818271b26194b094a0ba9021909250ba40923060b992a697a4a19496b395b380b3)) = box27970_10_gram46_run32 := by decide +kernel

private theorem box27970_10_gram46_run : box27970_10_gram45_left.bind (run row27970Orientation.signs 58 0xa09490839072a062a2b170b1b291b781978192818271b26194b094a0ba9021909250ba40923060b992a697a4a19496b395b380b3819391839083a25360b2a06250b140b1b2615341b03194b0325063b960b943b852b6a395a09563b498b395b365b391b381b361b380b3b08360b243b150b1b031) = box27970_10_gram46_run32 :=
  run_from_eq row27970Orientation.signs 32 26 0xa09490839072a062a2b170b1b291b781978192818271b26194b094a0ba9021909250ba40923060b992a697a4a19496b395b380b3819391839083a25360b2a06250b140b1b2615341b03194b0325063b960b943b852b6a395a09563b498b395b365b391b381b361b380b3b08360b243b150b1b031 box27970_10_gram46_run0_eq (box27970_10_gram46_run32_eq)

def box27970_10_gram46 : Tree 12 := .close 58 0xa09490839072a062a2b170b1b291b781978192818271b26194b094a0ba9021909250ba40923060b992a697a4a19496b395b380b3819391839083a25360b2a06250b140b1b2615341b03194b0325063b960b943b852b6a395a09563b498b395b365b391b381b361b380b3b08360b243b150b1b031
private theorem box27970_10_gram46_checked : box27970_10_gram46.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram45_left = true :=
  Tree.checkToFrom_close_eq box27970_10_gram46_run (by decide +kernel)

private def box27970_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram45_right.bind (run row27970Orientation.signs 25 0x972092a670b49083a253925370b1b781978152b091b0a39592b497a498b396b395b394b391b381b380b353b143b150b1b031))).map Grid.toRows)
private def box27970_10_gram47_run0 : Option (Grid 12) := box27970_10_gram47_run0Rows.map Grid.ofRows
private theorem box27970_10_gram47_run0_eq : (box27970_10_gram45_right.bind (run row27970Orientation.signs 25 0x972092a670b49083a253925370b1b781978152b091b0a39592b497a498b396b395b394b391b381b380b353b143b150b1b031)) = box27970_10_gram47_run0 := by decide +kernel

private theorem box27970_10_gram47_run : box27970_10_gram45_right.bind (run row27970Orientation.signs 25 0x972092a670b49083a253925370b1b781978152b091b0a39592b497a498b396b395b394b391b381b380b353b143b150b1b031) = box27970_10_gram47_run0 :=
  box27970_10_gram47_run0_eq

def box27970_10_gram47 : Tree 12 := .close 25 0x972092a670b49083a253925370b1b781978152b091b0a39592b497a498b396b395b394b391b381b380b353b143b150b1b031
private theorem box27970_10_gram47_checked : box27970_10_gram47.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram45_right = true :=
  Tree.checkToFrom_close_eq box27970_10_gram47_run (by decide +kernel)

def box27970_10_gram45 : Tree 12 := .split 27 0xa253b26161b4527364b173b875b461b340b1b78163b99683b08390835341a3b943b863b471b480b4ba5484b143b140b1b781b451b031 3 11 (-121861384716091) box27970_10_gram46 box27970_10_gram47
private theorem box27970_10_gram45_checked : box27970_10_gram45.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram44_left = true :=
  Tree.checkToFrom_split_eq box27970_10_gram45_run box27970_10_gram45_left_eq box27970_10_gram45_right_eq box27970_10_gram46_checked box27970_10_gram47_checked

private def box27970_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram44_right.bind (run row27970Orientation.signs 31 0x431040a990a4a06294b060b996b39683b0839083a25360b2b261534140313250a3b943b8528775b463b461b4ba5464b361b380b343b150b1b781b451b031))).map Grid.toRows)
private def box27970_10_gram48_run0 : Option (Grid 12) := box27970_10_gram48_run0Rows.map Grid.ofRows
private theorem box27970_10_gram48_run0_eq : (box27970_10_gram44_right.bind (run row27970Orientation.signs 31 0x431040a990a4a06294b060b996b39683b0839083a25360b2b261534140313250a3b943b8528775b463b461b4ba5464b361b380b343b150b1b781b451b031)) = box27970_10_gram48_run0 := by decide +kernel

private theorem box27970_10_gram48_run : box27970_10_gram44_right.bind (run row27970Orientation.signs 31 0x431040a990a4a06294b060b996b39683b0839083a25360b2b261534140313250a3b943b8528775b463b461b4ba5464b361b380b343b150b1b781b451b031) = box27970_10_gram48_run0 :=
  box27970_10_gram48_run0_eq

def box27970_10_gram48 : Tree 12 := .close 31 0x431040a990a4a06294b060b996b39683b0839083a25360b2b261534140313250a3b943b8528775b463b461b4ba5464b361b380b343b150b1b781b451b031
private theorem box27970_10_gram48_checked : box27970_10_gram48.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram44_right = true :=
  Tree.checkToFrom_close_eq box27970_10_gram48_run (by decide +kernel)

def box27970_10_gram44 : Tree 12 := .split 11 0x52b665b3b08363b980b4859396835341403143b898b3 1 11 (73974181508909) box27970_10_gram45 box27970_10_gram48
private theorem box27970_10_gram44_checked : box27970_10_gram44.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram42_right = true :=
  Tree.checkToFrom_split_eq box27970_10_gram44_run box27970_10_gram44_left_eq box27970_10_gram44_right_eq box27970_10_gram45_checked box27970_10_gram48_checked

def box27970_10_gram42 : Tree 12 := .split 14 0x827163b975b471b461b480b4b08363b480b484b143b1b781b451b031 3 11 (-127594070942670) box27970_10_gram43 box27970_10_gram44
private theorem box27970_10_gram42_checked : box27970_10_gram42.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram34_right = true :=
  Tree.checkToFrom_split_eq box27970_10_gram42_run box27970_10_gram42_left_eq box27970_10_gram42_right_eq box27970_10_gram43_checked box27970_10_gram44_checked

def box27970_10_gram34 : Tree 12 := .split 1 0x98b3 1 11 (66892972559672) box27970_10_gram35 box27970_10_gram42
private theorem box27970_10_gram34_checked : box27970_10_gram34.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram30_right = true :=
  Tree.checkToFrom_split_eq box27970_10_gram34_run box27970_10_gram34_left_eq box27970_10_gram34_right_eq box27970_10_gram35_checked box27970_10_gram42_checked

def box27970_10_gram30 : Tree 12 := .split 1 0xb451 3 11 (-139059443395828) box27970_10_gram31 box27970_10_gram34
theorem box27970_10_gram30_checked : box27970_10_gram30.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box27970_10_gram30_run box27970_10_gram30_left_eq box27970_10_gram30_right_eq box27970_10_gram31_checked box27970_10_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
