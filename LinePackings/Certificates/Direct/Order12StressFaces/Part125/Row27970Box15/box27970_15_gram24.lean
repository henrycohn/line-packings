module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box15.Bounds

/-! # Gram checks for row 27970 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram4_right.bind (run row27970Orientation.signs 5 0xb34175b443b1b781b451))).map Grid.toRows)
private def box27970_15_gram24_run0 : Option (Grid 12) := box27970_15_gram24_run0Rows.map Grid.ofRows
private theorem box27970_15_gram24_run0_eq : (box27970_15_gram4_right.bind (run row27970Orientation.signs 5 0xb34175b443b1b781b451)) = box27970_15_gram24_run0 := by decide +kernel

private theorem box27970_15_gram24_run : box27970_15_gram4_right.bind (run row27970Orientation.signs 5 0xb34175b443b1b781b451) = box27970_15_gram24_run0 :=
  box27970_15_gram24_run0_eq

private def box27970_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram24_run0 0 0 3 11 (-140682422214367) false).map Grid.toRows)
private def box27970_15_gram24_left : Option (Grid 12) := box27970_15_gram24_leftRows.map Grid.ofRows
private theorem box27970_15_gram24_left_eq : splitChild? row27970Orientation.signs box27970_15_gram24_run0 0 0 3 11 (-140682422214367) false = box27970_15_gram24_left := by decide +kernel

private def box27970_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram24_run0 0 0 3 11 (-140682422214367) true).map Grid.toRows)
private def box27970_15_gram24_right : Option (Grid 12) := box27970_15_gram24_rightRows.map Grid.ofRows
private theorem box27970_15_gram24_right_eq : splitChild? row27970Orientation.signs box27970_15_gram24_run0 0 0 3 11 (-140682422214367) true = box27970_15_gram24_right := by decide +kernel

private def box27970_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram24_left.bind (run row27970Orientation.signs 32 0x312032b992a6a253b26153419250923021303210a3b952b621b661b496b365b364b361b39083b2735273ba6363b943b8a39563b498b380b3968343b18091b34153413250524063b973b843b896a563b498b352b391b343b150b1b031))).map Grid.toRows)
private def box27970_15_gram25_run0 : Option (Grid 12) := box27970_15_gram25_run0Rows.map Grid.ofRows
private theorem box27970_15_gram25_run0_eq : (box27970_15_gram24_left.bind (run row27970Orientation.signs 32 0x312032b992a6a253b26153419250923021303210a3b952b621b661b496b365b364b361b39083b2735273ba6363b943b8a39563b498b380b3968343b18091b34153413250524063b973b843b896a563b498b352b391b343b150b1b031)) = box27970_15_gram25_run0 := by decide +kernel

private def box27970_15_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram25_run0.bind (run row27970Orientation.signs 14 0x312032b992a6a253b26153419250923021303210a3b952b621b661b4))).map Grid.toRows)
private def box27970_15_gram25_run32 : Option (Grid 12) := box27970_15_gram25_run32Rows.map Grid.ofRows
private theorem box27970_15_gram25_run32_eq : (box27970_15_gram25_run0.bind (run row27970Orientation.signs 14 0x312032b992a6a253b26153419250923021303210a3b952b621b661b4)) = box27970_15_gram25_run32 := by decide +kernel

private theorem box27970_15_gram25_run : box27970_15_gram24_left.bind (run row27970Orientation.signs 46 0x312032b992a6a253b26153419250923021303210a3b952b621b661b496b365b364b361b39083b2735273ba6363b943b8a39563b498b380b3968343b18091b34153413250524063b973b843b896a563b498b352b391b343b150b1b031) = box27970_15_gram25_run32 :=
  run_from_eq row27970Orientation.signs 32 14 0x312032b992a6a253b26153419250923021303210a3b952b621b661b496b365b364b361b39083b2735273ba6363b943b8a39563b498b380b3968343b18091b34153413250524063b973b843b896a563b498b352b391b343b150b1b031 box27970_15_gram25_run0_eq (box27970_15_gram25_run32_eq)

def box27970_15_gram25 : Tree 12 := .close 46 0x312032b992a6a253b26153419250923021303210a3b952b621b661b496b365b364b361b39083b2735273ba6363b943b8a39563b498b380b3968343b18091b34153413250524063b973b843b896a563b498b352b391b343b150b1b031
private theorem box27970_15_gram25_checked : box27970_15_gram25.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box27970_15_gram25_run (by decide +kernel)

private def box27970_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram24_right.bind (run row27970Orientation.signs 4 0xb083809198b391b3))).map Grid.toRows)
private def box27970_15_gram26_run0 : Option (Grid 12) := box27970_15_gram26_run0Rows.map Grid.ofRows
private theorem box27970_15_gram26_run0_eq : (box27970_15_gram24_right.bind (run row27970Orientation.signs 4 0xb083809198b391b3)) = box27970_15_gram26_run0 := by decide +kernel

private theorem box27970_15_gram26_run : box27970_15_gram24_right.bind (run row27970Orientation.signs 4 0xb083809198b391b3) = box27970_15_gram26_run0 :=
  box27970_15_gram26_run0_eq

private def box27970_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram26_run0 0 0 1 11 (67755169741055) false).map Grid.toRows)
private def box27970_15_gram26_left : Option (Grid 12) := box27970_15_gram26_leftRows.map Grid.ofRows
private theorem box27970_15_gram26_left_eq : splitChild? row27970Orientation.signs box27970_15_gram26_run0 0 0 1 11 (67755169741055) false = box27970_15_gram26_left := by decide +kernel

private def box27970_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram26_run0 0 0 1 11 (67755169741055) true).map Grid.toRows)
private def box27970_15_gram26_right : Option (Grid 12) := box27970_15_gram26_rightRows.map Grid.ofRows
private theorem box27970_15_gram26_right_eq : splitChild? row27970Orientation.signs box27970_15_gram26_run0 0 0 1 11 (67755169741055) true = box27970_15_gram26_right := by decide +kernel

private def box27970_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram26_left.bind (run row27970Orientation.signs 3 0x63b963b4b451))).map Grid.toRows)
private def box27970_15_gram27_run0 : Option (Grid 12) := box27970_15_gram27_run0Rows.map Grid.ofRows
private theorem box27970_15_gram27_run0_eq : (box27970_15_gram26_left.bind (run row27970Orientation.signs 3 0x63b963b4b451)) = box27970_15_gram27_run0 := by decide +kernel

private theorem box27970_15_gram27_run : box27970_15_gram26_left.bind (run row27970Orientation.signs 3 0x63b963b4b451) = box27970_15_gram27_run0 :=
  box27970_15_gram27_run0_eq

private def box27970_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram27_run0 0 0 3 11 (-130235018507944) false).map Grid.toRows)
private def box27970_15_gram27_left : Option (Grid 12) := box27970_15_gram27_leftRows.map Grid.ofRows
private theorem box27970_15_gram27_left_eq : splitChild? row27970Orientation.signs box27970_15_gram27_run0 0 0 3 11 (-130235018507944) false = box27970_15_gram27_left := by decide +kernel

private def box27970_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram27_run0 0 0 3 11 (-130235018507944) true).map Grid.toRows)
private def box27970_15_gram27_right : Option (Grid 12) := box27970_15_gram27_rightRows.map Grid.ofRows
private theorem box27970_15_gram27_right_eq : splitChild? row27970Orientation.signs box27970_15_gram27_run0 0 0 3 11 (-130235018507944) true = box27970_15_gram27_right := by decide +kernel

private def box27970_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram27_left.bind (run row27970Orientation.signs 32 0x31a0a130a310a3b9a1b4a062a2b1ba4060a9a1b4a05360b2a062a2b1b261ba902190a3b960a992a6a1b4ba63a253a053a062ba90a3b9ba93ba63a253a05360b2a062b26192302130a3b9a1945273ba63a25360b2b26194b03250a3b960b973b8528752b675b461b496b365b361b39083ba6364b150b140b1b781827163b9a39561b380b385938193a09396839183b08390838091534163b943b863b498b391b3968343b1b031))).map Grid.toRows)
private def box27970_15_gram28_run0 : Option (Grid 12) := box27970_15_gram28_run0Rows.map Grid.ofRows
private theorem box27970_15_gram28_run0_eq : (box27970_15_gram27_left.bind (run row27970Orientation.signs 32 0x31a0a130a310a3b9a1b4a062a2b1ba4060a9a1b4a05360b2a062a2b1b261ba902190a3b960a992a6a1b4ba63a253a053a062ba90a3b9ba93ba63a253a05360b2a062b26192302130a3b9a1945273ba63a25360b2b26194b03250a3b960b973b8528752b675b461b496b365b361b39083ba6364b150b140b1b781827163b9a39561b380b385938193a09396839183b08390838091534163b943b863b498b391b3968343b1b031)) = box27970_15_gram28_run0 := by decide +kernel

private def box27970_15_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram28_run0.bind (run row27970Orientation.signs 32 0x31a0a130a310a3b9a1b4a062a2b1ba4060a9a1b4a05360b2a062a2b1b261ba902190a3b960a992a6a1b4ba63a253a053a062ba90a3b9ba93ba63a253a05360b2a062b26192302130a3b9a1945273ba63a25360b2b26194b03250a3b960b973b8528752b675b4))).map Grid.toRows)
private def box27970_15_gram28_run32 : Option (Grid 12) := box27970_15_gram28_run32Rows.map Grid.ofRows
private theorem box27970_15_gram28_run32_eq : (box27970_15_gram28_run0.bind (run row27970Orientation.signs 32 0x31a0a130a310a3b9a1b4a062a2b1ba4060a9a1b4a05360b2a062a2b1b261ba902190a3b960a992a6a1b4ba63a253a053a062ba90a3b9ba93ba63a253a05360b2a062b26192302130a3b9a1945273ba63a25360b2b26194b03250a3b960b973b8528752b675b4)) = box27970_15_gram28_run32 := by decide +kernel

private def box27970_15_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram28_run32.bind (run row27970Orientation.signs 19 0x31a0a130a310a3b9a1b4a062a2b1ba4060a9a1b4a05360b2a062a2b1b261ba902190a3b960a9))).map Grid.toRows)
private def box27970_15_gram28_run64 : Option (Grid 12) := box27970_15_gram28_run64Rows.map Grid.ofRows
private theorem box27970_15_gram28_run64_eq : (box27970_15_gram28_run32.bind (run row27970Orientation.signs 19 0x31a0a130a310a3b9a1b4a062a2b1ba4060a9a1b4a05360b2a062a2b1b261ba902190a3b960a9)) = box27970_15_gram28_run64 := by decide +kernel

private theorem box27970_15_gram28_run : box27970_15_gram27_left.bind (run row27970Orientation.signs 83 0x31a0a130a310a3b9a1b4a062a2b1ba4060a9a1b4a05360b2a062a2b1b261ba902190a3b960a992a6a1b4ba63a253a053a062ba90a3b9ba93ba63a253a05360b2a062b26192302130a3b9a1945273ba63a25360b2b26194b03250a3b960b973b8528752b675b461b496b365b361b39083ba6364b150b140b1b781827163b9a39561b380b385938193a09396839183b08390838091534163b943b863b498b391b3968343b1b031) = box27970_15_gram28_run64 :=
  run_from_eq row27970Orientation.signs 32 51 0x31a0a130a310a3b9a1b4a062a2b1ba4060a9a1b4a05360b2a062a2b1b261ba902190a3b960a992a6a1b4ba63a253a053a062ba90a3b9ba93ba63a253a05360b2a062b26192302130a3b9a1945273ba63a25360b2b26194b03250a3b960b973b8528752b675b461b496b365b361b39083ba6364b150b140b1b781827163b9a39561b380b385938193a09396839183b08390838091534163b943b863b498b391b3968343b1b031 box27970_15_gram28_run0_eq (run_from_eq row27970Orientation.signs 32 19 0x31a0a130a310a3b9a1b4a062a2b1ba4060a9a1b4a05360b2a062a2b1b261ba902190a3b960a992a6a1b4ba63a253a053a062ba90a3b9ba93ba63a253a05360b2a062b26192302130a3b9a1945273ba63a25360b2b26194b03250a3b960b973b8528752b675b4 box27970_15_gram28_run32_eq (box27970_15_gram28_run64_eq))

def box27970_15_gram28 : Tree 12 := .close 83 0x31a0a130a310a3b9a1b4a062a2b1ba4060a9a1b4a05360b2a062a2b1b261ba902190a3b960a992a6a1b4ba63a253a053a062ba90a3b9ba93ba63a253a05360b2a062b26192302130a3b9a1945273ba63a25360b2b26194b03250a3b960b973b8528752b675b461b496b365b361b39083ba6364b150b140b1b781827163b9a39561b380b385938193a09396839183b08390838091534163b943b863b498b391b3968343b1b031
private theorem box27970_15_gram28_checked : box27970_15_gram28.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram27_left = true :=
  Tree.checkToFrom_close_eq box27970_15_gram28_run (by decide +kernel)

private def box27970_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram27_right.bind (run row27970Orientation.signs 10 0x61b3a093b0839083809163b9968343b898b391b3))).map Grid.toRows)
private def box27970_15_gram29_run0 : Option (Grid 12) := box27970_15_gram29_run0Rows.map Grid.ofRows
private theorem box27970_15_gram29_run0_eq : (box27970_15_gram27_right.bind (run row27970Orientation.signs 10 0x61b3a093b0839083809163b9968343b898b391b3)) = box27970_15_gram29_run0 := by decide +kernel

private theorem box27970_15_gram29_run : box27970_15_gram27_right.bind (run row27970Orientation.signs 10 0x61b3a093b0839083809163b9968343b898b391b3) = box27970_15_gram29_run0 :=
  box27970_15_gram29_run0_eq

private def box27970_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram29_run0 0 0 1 11 (61442036776479) false).map Grid.toRows)
private def box27970_15_gram29_left : Option (Grid 12) := box27970_15_gram29_leftRows.map Grid.ofRows
private theorem box27970_15_gram29_left_eq : splitChild? row27970Orientation.signs box27970_15_gram29_run0 0 0 1 11 (61442036776479) false = box27970_15_gram29_left := by decide +kernel

private def box27970_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram29_run0 0 0 1 11 (61442036776479) true).map Grid.toRows)
private def box27970_15_gram29_right : Option (Grid 12) := box27970_15_gram29_rightRows.map Grid.ofRows
private theorem box27970_15_gram29_right_eq : splitChild? row27970Orientation.signs box27970_15_gram29_run0 0 0 1 11 (61442036776479) true = box27970_15_gram29_right := by decide +kernel

private def box27970_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram29_left.bind (run row27970Orientation.signs 32 0x90a4a06294b0a2b0ba9060b2a062a2818271b26121b060b9a895a09571b4a19495b3a893859396839083a86360b253b1b781b261534194b091b021b063b461b480b4b27481b384b164b143b142b150b140b1b451b031))).map Grid.toRows)
private def box27970_15_gram30_run0 : Option (Grid 12) := box27970_15_gram30_run0Rows.map Grid.ofRows
private theorem box27970_15_gram30_run0_eq : (box27970_15_gram29_left.bind (run row27970Orientation.signs 32 0x90a4a06294b0a2b0ba9060b2a062a2818271b26121b060b9a895a09571b4a19495b3a893859396839083a86360b253b1b781b261534194b091b021b063b461b480b4b27481b384b164b143b142b150b140b1b451b031)) = box27970_15_gram30_run0 := by decide +kernel

private def box27970_15_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram30_run0.bind (run row27970Orientation.signs 11 0x90a4a06294b0a2b0ba9060b2a062a2818271b26121b0))).map Grid.toRows)
private def box27970_15_gram30_run32 : Option (Grid 12) := box27970_15_gram30_run32Rows.map Grid.ofRows
private theorem box27970_15_gram30_run32_eq : (box27970_15_gram30_run0.bind (run row27970Orientation.signs 11 0x90a4a06294b0a2b0ba9060b2a062a2818271b26121b0)) = box27970_15_gram30_run32 := by decide +kernel

private theorem box27970_15_gram30_run : box27970_15_gram29_left.bind (run row27970Orientation.signs 43 0x90a4a06294b0a2b0ba9060b2a062a2818271b26121b060b9a895a09571b4a19495b3a893859396839083a86360b253b1b781b261534194b091b021b063b461b480b4b27481b384b164b143b142b150b140b1b451b031) = box27970_15_gram30_run32 :=
  run_from_eq row27970Orientation.signs 32 11 0x90a4a06294b0a2b0ba9060b2a062a2818271b26121b060b9a895a09571b4a19495b3a893859396839083a86360b253b1b781b261534194b091b021b063b461b480b4b27481b384b164b143b142b150b140b1b451b031 box27970_15_gram30_run0_eq (box27970_15_gram30_run32_eq)

def box27970_15_gram30 : Tree 12 := .close 43 0x90a4a06294b0a2b0ba9060b2a062a2818271b26121b060b9a895a09571b4a19495b3a893859396839083a86360b253b1b781b261534194b091b021b063b461b480b4b27481b384b164b143b142b150b140b1b451b031
private theorem box27970_15_gram30_checked : box27970_15_gram30.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram29_left = true :=
  Tree.checkToFrom_close_eq box27970_15_gram30_run (by decide +kernel)

private def box27970_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram29_right.bind (run row27970Orientation.signs 32 0xa253528775b4859360b2b7818271b2613250528752b6a39575b492b471b495b365b361b350b1b781534194b063b971b461b480b396839183b08364b143b143b863b480b481b361b384b143b140b1b781b451b031))).map Grid.toRows)
private def box27970_15_gram31_run0 : Option (Grid 12) := box27970_15_gram31_run0Rows.map Grid.ofRows
private theorem box27970_15_gram31_run0_eq : (box27970_15_gram29_right.bind (run row27970Orientation.signs 32 0xa253528775b4859360b2b7818271b2613250528752b6a39575b492b471b495b365b361b350b1b781534194b063b971b461b480b396839183b08364b143b143b863b480b481b361b384b143b140b1b781b451b031)) = box27970_15_gram31_run0 := by decide +kernel

private def box27970_15_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram31_run0.bind (run row27970Orientation.signs 10 0xa253528775b4859360b2b7818271b26132505287))).map Grid.toRows)
private def box27970_15_gram31_run32 : Option (Grid 12) := box27970_15_gram31_run32Rows.map Grid.ofRows
private theorem box27970_15_gram31_run32_eq : (box27970_15_gram31_run0.bind (run row27970Orientation.signs 10 0xa253528775b4859360b2b7818271b26132505287)) = box27970_15_gram31_run32 := by decide +kernel

private theorem box27970_15_gram31_run : box27970_15_gram29_right.bind (run row27970Orientation.signs 42 0xa253528775b4859360b2b7818271b2613250528752b6a39575b492b471b495b365b361b350b1b781534194b063b971b461b480b396839183b08364b143b143b863b480b481b361b384b143b140b1b781b451b031) = box27970_15_gram31_run32 :=
  run_from_eq row27970Orientation.signs 32 10 0xa253528775b4859360b2b7818271b2613250528752b6a39575b492b471b495b365b361b350b1b781534194b063b971b461b480b396839183b08364b143b143b863b480b481b361b384b143b140b1b781b451b031 box27970_15_gram31_run0_eq (box27970_15_gram31_run32_eq)

private def box27970_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram31_run32 0 0 3 11 (-125011316654733) false).map Grid.toRows)
private def box27970_15_gram31_left : Option (Grid 12) := box27970_15_gram31_leftRows.map Grid.ofRows
private theorem box27970_15_gram31_left_eq : splitChild? row27970Orientation.signs box27970_15_gram31_run32 0 0 3 11 (-125011316654733) false = box27970_15_gram31_left := by decide +kernel

private def box27970_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram31_run32 0 0 3 11 (-125011316654733) true).map Grid.toRows)
private def box27970_15_gram31_right : Option (Grid 12) := box27970_15_gram31_rightRows.map Grid.ofRows
private theorem box27970_15_gram31_right_eq : splitChild? row27970Orientation.signs box27970_15_gram31_run32 0 0 3 11 (-125011316654733) true = box27970_15_gram31_right := by decide +kernel

private def box27970_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram31_left.bind (run row27970Orientation.signs 32 0xa094a062a2b1b29192818271b26194b094a0ba90ba40213032b960b992a6a19496b39083b263a253925360b2a0629281b261534194b091b021603250a3b963b960b952b663b498b395b365b391b361b380b39083ba63a05360b243b180b150b140b1b031))).map Grid.toRows)
private def box27970_15_gram32_run0 : Option (Grid 12) := box27970_15_gram32_run0Rows.map Grid.ofRows
private theorem box27970_15_gram32_run0_eq : (box27970_15_gram31_left.bind (run row27970Orientation.signs 32 0xa094a062a2b1b29192818271b26194b094a0ba90ba40213032b960b992a6a19496b39083b263a253925360b2a0629281b261534194b091b021603250a3b963b960b952b663b498b395b365b391b361b380b39083ba63a05360b243b180b150b140b1b031)) = box27970_15_gram32_run0 := by decide +kernel

private def box27970_15_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram32_run0.bind (run row27970Orientation.signs 18 0xa094a062a2b1b29192818271b26194b094a0ba90ba40213032b960b992a6a19496b39083))).map Grid.toRows)
private def box27970_15_gram32_run32 : Option (Grid 12) := box27970_15_gram32_run32Rows.map Grid.ofRows
private theorem box27970_15_gram32_run32_eq : (box27970_15_gram32_run0.bind (run row27970Orientation.signs 18 0xa094a062a2b1b29192818271b26194b094a0ba90ba40213032b960b992a6a19496b39083)) = box27970_15_gram32_run32 := by decide +kernel

private theorem box27970_15_gram32_run : box27970_15_gram31_left.bind (run row27970Orientation.signs 50 0xa094a062a2b1b29192818271b26194b094a0ba90ba40213032b960b992a6a19496b39083b263a253925360b2a0629281b261534194b091b021603250a3b963b960b952b663b498b395b365b391b361b380b39083ba63a05360b243b180b150b140b1b031) = box27970_15_gram32_run32 :=
  run_from_eq row27970Orientation.signs 32 18 0xa094a062a2b1b29192818271b26194b094a0ba90ba40213032b960b992a6a19496b39083b263a253925360b2a0629281b261534194b091b021603250a3b963b960b952b663b498b395b365b391b361b380b39083ba63a05360b243b180b150b140b1b031 box27970_15_gram32_run0_eq (box27970_15_gram32_run32_eq)

def box27970_15_gram32 : Tree 12 := .close 50 0xa094a062a2b1b29192818271b26194b094a0ba90ba40213032b960b992a6a19496b39083b263a253925360b2a0629281b261534194b091b021603250a3b963b960b952b663b498b395b365b391b361b380b39083ba63a05360b243b180b150b140b1b031
private theorem box27970_15_gram32_checked : box27970_15_gram32.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram31_left = true :=
  Tree.checkToFrom_close_eq box27970_15_gram32_run (by decide +kernel)

private def box27970_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram31_right.bind (run row27970Orientation.signs 32 0xa692a2b1b2819281827196b021b0ba90b2908290a1909250ba4092a6a09571b4a19491b381939083a25360b2a062a2b152b1b781b26196b094b091b021b0ba903250ba4060b9a395a095a19498b396b395b394b391b381b361b380b390839453a06253b143b180b160b150b140b1b031))).map Grid.toRows)
private def box27970_15_gram33_run0 : Option (Grid 12) := box27970_15_gram33_run0Rows.map Grid.ofRows
private theorem box27970_15_gram33_run0_eq : (box27970_15_gram31_right.bind (run row27970Orientation.signs 32 0xa692a2b1b2819281827196b021b0ba90b2908290a1909250ba4092a6a09571b4a19491b381939083a25360b2a062a2b152b1b781b26196b094b091b021b0ba903250ba4060b9a395a095a19498b396b395b394b391b381b361b380b390839453a06253b143b180b160b150b140b1b031)) = box27970_15_gram33_run0 := by decide +kernel

private def box27970_15_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram33_run0.bind (run row27970Orientation.signs 24 0xa692a2b1b2819281827196b021b0ba90b2908290a1909250ba4092a6a09571b4a19491b381939083a25360b2a062a2b1))).map Grid.toRows)
private def box27970_15_gram33_run32 : Option (Grid 12) := box27970_15_gram33_run32Rows.map Grid.ofRows
private theorem box27970_15_gram33_run32_eq : (box27970_15_gram33_run0.bind (run row27970Orientation.signs 24 0xa692a2b1b2819281827196b021b0ba90b2908290a1909250ba4092a6a09571b4a19491b381939083a25360b2a062a2b1)) = box27970_15_gram33_run32 := by decide +kernel

private theorem box27970_15_gram33_run : box27970_15_gram31_right.bind (run row27970Orientation.signs 56 0xa692a2b1b2819281827196b021b0ba90b2908290a1909250ba4092a6a09571b4a19491b381939083a25360b2a062a2b152b1b781b26196b094b091b021b0ba903250ba4060b9a395a095a19498b396b395b394b391b381b361b380b390839453a06253b143b180b160b150b140b1b031) = box27970_15_gram33_run32 :=
  run_from_eq row27970Orientation.signs 32 24 0xa692a2b1b2819281827196b021b0ba90b2908290a1909250ba4092a6a09571b4a19491b381939083a25360b2a062a2b152b1b781b26196b094b091b021b0ba903250ba4060b9a395a095a19498b396b395b394b391b381b361b380b390839453a06253b143b180b160b150b140b1b031 box27970_15_gram33_run0_eq (box27970_15_gram33_run32_eq)

def box27970_15_gram33 : Tree 12 := .close 56 0xa692a2b1b2819281827196b021b0ba90b2908290a1909250ba4092a6a09571b4a19491b381939083a25360b2a062a2b152b1b781b26196b094b091b021b0ba903250ba4060b9a395a095a19498b396b395b394b391b381b361b380b390839453a06253b143b180b160b150b140b1b031
private theorem box27970_15_gram33_checked : box27970_15_gram33.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box27970_15_gram33_run (by decide +kernel)

def box27970_15_gram31 : Tree 12 := .split 42 0xa253528775b4859360b2b7818271b2613250528752b6a39575b492b471b495b365b361b350b1b781534194b063b971b461b480b396839183b08364b143b143b863b480b481b361b384b143b140b1b781b451b031 3 11 (-125011316654733) box27970_15_gram32 box27970_15_gram33
private theorem box27970_15_gram31_checked : box27970_15_gram31.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram29_right = true :=
  Tree.checkToFrom_split_eq box27970_15_gram31_run box27970_15_gram31_left_eq box27970_15_gram31_right_eq box27970_15_gram32_checked box27970_15_gram33_checked

def box27970_15_gram29 : Tree 12 := .split 10 0x61b3a093b0839083809163b9968343b898b391b3 1 11 (61442036776479) box27970_15_gram30 box27970_15_gram31
private theorem box27970_15_gram29_checked : box27970_15_gram29.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram27_right = true :=
  Tree.checkToFrom_split_eq box27970_15_gram29_run box27970_15_gram29_left_eq box27970_15_gram29_right_eq box27970_15_gram30_checked box27970_15_gram31_checked

def box27970_15_gram27 : Tree 12 := .split 3 0x63b963b4b451 3 11 (-130235018507944) box27970_15_gram28 box27970_15_gram29
private theorem box27970_15_gram27_checked : box27970_15_gram27.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram26_left = true :=
  Tree.checkToFrom_split_eq box27970_15_gram27_run box27970_15_gram27_left_eq box27970_15_gram27_right_eq box27970_15_gram28_checked box27970_15_gram29_checked

private def box27970_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram26_right.bind (run row27970Orientation.signs 31 0x80b475b4a05350b1b78182715341403163b943b8528771b48593a0939683b0839083b781b34163b943b896b475b463b471b480b484b143b1b781b451b031))).map Grid.toRows)
private def box27970_15_gram34_run0 : Option (Grid 12) := box27970_15_gram34_run0Rows.map Grid.ofRows
private theorem box27970_15_gram34_run0_eq : (box27970_15_gram26_right.bind (run row27970Orientation.signs 31 0x80b475b4a05350b1b78182715341403163b943b8528771b48593a0939683b0839083b781b34163b943b896b475b463b471b480b484b143b1b781b451b031)) = box27970_15_gram34_run0 := by decide +kernel

private theorem box27970_15_gram34_run : box27970_15_gram26_right.bind (run row27970Orientation.signs 31 0x80b475b4a05350b1b78182715341403163b943b8528771b48593a0939683b0839083b781b34163b943b896b475b463b471b480b484b143b1b781b451b031) = box27970_15_gram34_run0 :=
  box27970_15_gram34_run0_eq

private def box27970_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram34_run0 0 0 3 11 (-128285335857361) false).map Grid.toRows)
private def box27970_15_gram34_left : Option (Grid 12) := box27970_15_gram34_leftRows.map Grid.ofRows
private theorem box27970_15_gram34_left_eq : splitChild? row27970Orientation.signs box27970_15_gram34_run0 0 0 3 11 (-128285335857361) false = box27970_15_gram34_left := by decide +kernel

private def box27970_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_15_gram34_run0 0 0 3 11 (-128285335857361) true).map Grid.toRows)
private def box27970_15_gram34_right : Option (Grid 12) := box27970_15_gram34_rightRows.map Grid.ofRows
private theorem box27970_15_gram34_right_eq : splitChild? row27970Orientation.signs box27970_15_gram34_run0 0 0 3 11 (-128285335857361) true = box27970_15_gram34_right := by decide +kernel

private def box27970_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram34_left.bind (run row27970Orientation.signs 26 0x312032b921b692a696b361b3b263a253b2619250325092303210a3b963b952b621b663b461b465b361b39083ba6343b150b1b031))).map Grid.toRows)
private def box27970_15_gram35_run0 : Option (Grid 12) := box27970_15_gram35_run0Rows.map Grid.ofRows
private theorem box27970_15_gram35_run0_eq : (box27970_15_gram34_left.bind (run row27970Orientation.signs 26 0x312032b921b692a696b361b3b263a253b2619250325092303210a3b963b952b621b663b461b465b361b39083ba6343b150b1b031)) = box27970_15_gram35_run0 := by decide +kernel

private theorem box27970_15_gram35_run : box27970_15_gram34_left.bind (run row27970Orientation.signs 26 0x312032b921b692a696b361b3b263a253b2619250325092303210a3b963b952b621b663b461b465b361b39083ba6343b150b1b031) = box27970_15_gram35_run0 :=
  box27970_15_gram35_run0_eq

def box27970_15_gram35 : Tree 12 := .close 26 0x312032b921b692a696b361b3b263a253b2619250325092303210a3b963b952b621b663b461b465b361b39083ba6343b150b1b031
private theorem box27970_15_gram35_checked : box27970_15_gram35.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram34_left = true :=
  Tree.checkToFrom_close_eq box27970_15_gram35_run (by decide +kernel)

private def box27970_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram34_right.bind (run row27970Orientation.signs 32 0x94b094a0b0a940a9b0a4a062a2b1b261ba902190ba4060a992a6a1b460b2a062a2b1b261ba902190925092a6a1949183a253925360b2a062b261219092302130a3b992a661b45273ba63a25360b264b1b26194b032502130a3b960b9528752b6a09561b496b395b365b361b3ba9385939083ba6364b150b153414031325063b973b843b852b6a39598b396b395b365b391b361b380b3b083))).map Grid.toRows)
private def box27970_15_gram36_run0 : Option (Grid 12) := box27970_15_gram36_run0Rows.map Grid.ofRows
private theorem box27970_15_gram36_run0_eq : (box27970_15_gram34_right.bind (run row27970Orientation.signs 32 0x94b094a0b0a940a9b0a4a062a2b1b261ba902190ba4060a992a6a1b460b2a062a2b1b261ba902190925092a6a1949183a253925360b2a062b261219092302130a3b992a661b45273ba63a25360b264b1b26194b032502130a3b960b9528752b6a09561b496b395b365b361b3ba9385939083ba6364b150b153414031325063b973b843b852b6a39598b396b395b365b391b361b380b3b083)) = box27970_15_gram36_run0 := by decide +kernel

private def box27970_15_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram36_run0.bind (run row27970Orientation.signs 32 0x94b094a0b0a940a9b0a4a062a2b1b261ba902190ba4060a992a6a1b460b2a062a2b1b261ba902190925092a6a1949183a253925360b2a062b261219092302130a3b992a661b45273ba63a25360b264b1b26194b032502130))).map Grid.toRows)
private def box27970_15_gram36_run32 : Option (Grid 12) := box27970_15_gram36_run32Rows.map Grid.ofRows
private theorem box27970_15_gram36_run32_eq : (box27970_15_gram36_run0.bind (run row27970Orientation.signs 32 0x94b094a0b0a940a9b0a4a062a2b1b261ba902190ba4060a992a6a1b460b2a062a2b1b261ba902190925092a6a1949183a253925360b2a062b261219092302130a3b992a661b45273ba63a25360b264b1b26194b032502130)) = box27970_15_gram36_run32 := by decide +kernel

private def box27970_15_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_15_gram36_run32.bind (run row27970Orientation.signs 12 0x94b094a0b0a940a9b0a4a062a2b1b261ba902190ba4060a9))).map Grid.toRows)
private def box27970_15_gram36_run64 : Option (Grid 12) := box27970_15_gram36_run64Rows.map Grid.ofRows
private theorem box27970_15_gram36_run64_eq : (box27970_15_gram36_run32.bind (run row27970Orientation.signs 12 0x94b094a0b0a940a9b0a4a062a2b1b261ba902190ba4060a9)) = box27970_15_gram36_run64 := by decide +kernel

private theorem box27970_15_gram36_run : box27970_15_gram34_right.bind (run row27970Orientation.signs 76 0x94b094a0b0a940a9b0a4a062a2b1b261ba902190ba4060a992a6a1b460b2a062a2b1b261ba902190925092a6a1949183a253925360b2a062b261219092302130a3b992a661b45273ba63a25360b264b1b26194b032502130a3b960b9528752b6a09561b496b395b365b361b3ba9385939083ba6364b150b153414031325063b973b843b852b6a39598b396b395b365b391b361b380b3b083) = box27970_15_gram36_run64 :=
  run_from_eq row27970Orientation.signs 32 44 0x94b094a0b0a940a9b0a4a062a2b1b261ba902190ba4060a992a6a1b460b2a062a2b1b261ba902190925092a6a1949183a253925360b2a062b261219092302130a3b992a661b45273ba63a25360b264b1b26194b032502130a3b960b9528752b6a09561b496b395b365b361b3ba9385939083ba6364b150b153414031325063b973b843b852b6a39598b396b395b365b391b361b380b3b083 box27970_15_gram36_run0_eq (run_from_eq row27970Orientation.signs 32 12 0x94b094a0b0a940a9b0a4a062a2b1b261ba902190ba4060a992a6a1b460b2a062a2b1b261ba902190925092a6a1949183a253925360b2a062b261219092302130a3b992a661b45273ba63a25360b264b1b26194b032502130 box27970_15_gram36_run32_eq (box27970_15_gram36_run64_eq))

def box27970_15_gram36 : Tree 12 := .close 76 0x94b094a0b0a940a9b0a4a062a2b1b261ba902190ba4060a992a6a1b460b2a062a2b1b261ba902190925092a6a1949183a253925360b2a062b261219092302130a3b992a661b45273ba63a25360b264b1b26194b032502130a3b960b9528752b6a09561b496b395b365b361b3ba9385939083ba6364b150b153414031325063b973b843b852b6a39598b396b395b365b391b361b380b3b083
private theorem box27970_15_gram36_checked : box27970_15_gram36.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram34_right = true :=
  Tree.checkToFrom_close_eq box27970_15_gram36_run (by decide +kernel)

def box27970_15_gram34 : Tree 12 := .split 31 0x80b475b4a05350b1b78182715341403163b943b8528771b48593a0939683b0839083b781b34163b943b896b475b463b471b480b484b143b1b781b451b031 3 11 (-128285335857361) box27970_15_gram35 box27970_15_gram36
private theorem box27970_15_gram34_checked : box27970_15_gram34.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box27970_15_gram34_run box27970_15_gram34_left_eq box27970_15_gram34_right_eq box27970_15_gram35_checked box27970_15_gram36_checked

def box27970_15_gram26 : Tree 12 := .split 4 0xb083809198b391b3 1 11 (67755169741055) box27970_15_gram27 box27970_15_gram34
private theorem box27970_15_gram26_checked : box27970_15_gram26.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box27970_15_gram26_run box27970_15_gram26_left_eq box27970_15_gram26_right_eq box27970_15_gram27_checked box27970_15_gram34_checked

def box27970_15_gram24 : Tree 12 := .split 5 0xb34175b443b1b781b451 3 11 (-140682422214367) box27970_15_gram25 box27970_15_gram26
theorem box27970_15_gram24_checked : box27970_15_gram24.checkToFrom row27970Orientation.signs (fun _ => false) box27970_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box27970_15_gram24_run box27970_15_gram24_left_eq box27970_15_gram24_right_eq box27970_15_gram25_checked box27970_15_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
