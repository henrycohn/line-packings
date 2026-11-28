module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21897Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21897 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21897_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21897Pattern row21897Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box21897_0_start : Option (Grid 12) := box21897_0_startRows.map Grid.ofRows
private theorem box21897_0_start_eq : (some (angleStart row21897Pattern row21897Cuts (203787883138514, 204157319045446))) = box21897_0_start := by decide +kernel

private def box21897_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_0_start.bind (run row21897Orientation.signs 13 0x2130321021532130321021303210215332102153946021303210))).map Grid.toRows)
private def box21897_0_gram0_run0 : Option (Grid 12) := box21897_0_gram0_run0Rows.map Grid.ofRows
private theorem box21897_0_gram0_run0_eq : (box21897_0_start.bind (run row21897Orientation.signs 13 0x2130321021532130321021303210215332102153946021303210)) = box21897_0_gram0_run0 := by decide +kernel

private theorem box21897_0_gram0_run : box21897_0_start.bind (run row21897Orientation.signs 13 0x2130321021532130321021303210215332102153946021303210) = box21897_0_gram0_run0 :=
  box21897_0_gram0_run0_eq

private def box21897_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_0_gram0_run0 0 0 3 10 (-104174497601607) false).map Grid.toRows)
private def box21897_0_gram0_left : Option (Grid 12) := box21897_0_gram0_leftRows.map Grid.ofRows
private theorem box21897_0_gram0_left_eq : splitChild? row21897Orientation.signs box21897_0_gram0_run0 0 0 3 10 (-104174497601607) false = box21897_0_gram0_left := by decide +kernel

private def box21897_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_0_gram0_run0 0 0 3 10 (-104174497601607) true).map Grid.toRows)
private def box21897_0_gram0_right : Option (Grid 12) := box21897_0_gram0_rightRows.map Grid.ofRows
private theorem box21897_0_gram0_right_eq : splitChild? row21897Orientation.signs box21897_0_gram0_run0 0 0 3 10 (-104174497601607) true = box21897_0_gram0_right := by decide +kernel

private def box21897_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_0_gram0_left.bind (run row21897Orientation.signs 32 0xb064b69363727652b35275326532654154b061b0b690b310b210321063b940b9b094b352b052b2a1502194b0b6402130321073a821a590b4a152b052a132b2a150212130321021a5a743a152a13221303210))).map Grid.toRows)
private def box21897_0_gram1_run0 : Option (Grid 12) := box21897_0_gram1_run0Rows.map Grid.ofRows
private theorem box21897_0_gram1_run0_eq : (box21897_0_gram0_left.bind (run row21897Orientation.signs 32 0xb064b69363727652b35275326532654154b061b0b690b310b210321063b940b9b094b352b052b2a1502194b0b6402130321073a821a590b4a152b052a132b2a150212130321021a5a743a152a13221303210)) = box21897_0_gram1_run0 := by decide +kernel

private def box21897_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_0_gram1_run0.bind (run row21897Orientation.signs 9 0xb064b69363727652b35275326532654154b0))).map Grid.toRows)
private def box21897_0_gram1_run32 : Option (Grid 12) := box21897_0_gram1_run32Rows.map Grid.ofRows
private theorem box21897_0_gram1_run32_eq : (box21897_0_gram1_run0.bind (run row21897Orientation.signs 9 0xb064b69363727652b35275326532654154b0)) = box21897_0_gram1_run32 := by decide +kernel

private theorem box21897_0_gram1_run : box21897_0_gram0_left.bind (run row21897Orientation.signs 41 0xb064b69363727652b35275326532654154b061b0b690b310b210321063b940b9b094b352b052b2a1502194b0b6402130321073a821a590b4a152b052a132b2a150212130321021a5a743a152a13221303210) = box21897_0_gram1_run32 :=
  run_from_eq row21897Orientation.signs 32 9 0xb064b69363727652b35275326532654154b061b0b690b310b210321063b940b9b094b352b052b2a1502194b0b6402130321073a821a590b4a152b052a132b2a150212130321021a5a743a152a13221303210 box21897_0_gram1_run0_eq (box21897_0_gram1_run32_eq)

def box21897_0_gram1 : Tree 12 := .close 41 0xb064b69363727652b35275326532654154b061b0b690b310b210321063b940b9b094b352b052b2a1502194b0b6402130321073a821a590b4a152b052a132b2a150212130321021a5a743a152a13221303210
private theorem box21897_0_gram1_checked : box21897_0_gram1.checkToFrom row21897Orientation.signs (fun _ => false) box21897_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box21897_0_gram1_run (by decide +kernel)

private def box21897_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_0_gram0_right.bind (run row21897Orientation.signs 12 0xa13250212130321073852153753221303210b3a573852153))).map Grid.toRows)
private def box21897_0_gram2_run0 : Option (Grid 12) := box21897_0_gram2_run0Rows.map Grid.ofRows
private theorem box21897_0_gram2_run0_eq : (box21897_0_gram0_right.bind (run row21897Orientation.signs 12 0xa13250212130321073852153753221303210b3a573852153)) = box21897_0_gram2_run0 := by decide +kernel

private theorem box21897_0_gram2_run : box21897_0_gram0_right.bind (run row21897Orientation.signs 12 0xa13250212130321073852153753221303210b3a573852153) = box21897_0_gram2_run0 :=
  box21897_0_gram2_run0_eq

private def box21897_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_0_gram2_run0 0 0 1 10 (128605150880657) false).map Grid.toRows)
private def box21897_0_gram2_left : Option (Grid 12) := box21897_0_gram2_leftRows.map Grid.ofRows
private theorem box21897_0_gram2_left_eq : splitChild? row21897Orientation.signs box21897_0_gram2_run0 0 0 1 10 (128605150880657) false = box21897_0_gram2_left := by decide +kernel

private def box21897_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21897Orientation.signs box21897_0_gram2_run0 0 0 1 10 (128605150880657) true).map Grid.toRows)
private def box21897_0_gram2_right : Option (Grid 12) := box21897_0_gram2_rightRows.map Grid.ofRows
private theorem box21897_0_gram2_right_eq : splitChild? row21897Orientation.signs box21897_0_gram2_run0 0 0 1 10 (128605150880657) true = box21897_0_gram2_right := by decide +kernel

private def box21897_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_0_gram2_left.bind (run row21897Orientation.signs 32 0x97539762736275329541924192317621532194b042b061b021b0b690b490946091409130321063b940b9b1a5738591b490b4b094b352b0527532a132b2a194b0b490b6402130321021a590b4b052b2a1))).map Grid.toRows)
private def box21897_0_gram3_run0 : Option (Grid 12) := box21897_0_gram3_run0Rows.map Grid.ofRows
private theorem box21897_0_gram3_run0_eq : (box21897_0_gram2_left.bind (run row21897Orientation.signs 32 0x97539762736275329541924192317621532194b042b061b021b0b690b490946091409130321063b940b9b1a5738591b490b4b094b352b0527532a132b2a194b0b490b6402130321021a590b4b052b2a1)) = box21897_0_gram3_run0 := by decide +kernel

private def box21897_0_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_0_gram3_run0.bind (run row21897Orientation.signs 8 0x97539762736275329541924192317621))).map Grid.toRows)
private def box21897_0_gram3_run32 : Option (Grid 12) := box21897_0_gram3_run32Rows.map Grid.ofRows
private theorem box21897_0_gram3_run32_eq : (box21897_0_gram3_run0.bind (run row21897Orientation.signs 8 0x97539762736275329541924192317621)) = box21897_0_gram3_run32 := by decide +kernel

private theorem box21897_0_gram3_run : box21897_0_gram2_left.bind (run row21897Orientation.signs 40 0x97539762736275329541924192317621532194b042b061b021b0b690b490946091409130321063b940b9b1a5738591b490b4b094b352b0527532a132b2a194b0b490b6402130321021a590b4b052b2a1) = box21897_0_gram3_run32 :=
  run_from_eq row21897Orientation.signs 32 8 0x97539762736275329541924192317621532194b042b061b021b0b690b490946091409130321063b940b9b1a5738591b490b4b094b352b0527532a132b2a194b0b490b6402130321021a590b4b052b2a1 box21897_0_gram3_run0_eq (box21897_0_gram3_run32_eq)

def box21897_0_gram3 : Tree 12 := .close 40 0x97539762736275329541924192317621532194b042b061b021b0b690b490946091409130321063b940b9b1a5738591b490b4b094b352b0527532a132b2a194b0b490b6402130321021a590b4b052b2a1
private theorem box21897_0_gram3_checked : box21897_0_gram3.checkToFrom row21897Orientation.signs (fun _ => false) box21897_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box21897_0_gram3_run (by decide +kernel)

private def box21897_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_0_gram2_right.bind (run row21897Orientation.signs 32 0x5431549094604360634095ba53baa3b963b943b9b3a9a9b5b3a590b443a2b05240515490a9609460b64095ba53baa3b9b3a9a9b5b3a5b2a3b05254a1a05140515490a96095baa3b9b3a9a9b5b3a5b2a3a13254a1a051a96095baa3b9b3a9a9b5b3a5a132a051a96095baa3b9a9b5b3a5a132a05195baa3b9a9b5b3a5a13295baa3b9a9b5b3a595baa3b9a9b5b3a563a295baa3b9a960a051))).map Grid.toRows)
private def box21897_0_gram4_run0 : Option (Grid 12) := box21897_0_gram4_run0Rows.map Grid.ofRows
private theorem box21897_0_gram4_run0_eq : (box21897_0_gram2_right.bind (run row21897Orientation.signs 32 0x5431549094604360634095ba53baa3b963b943b9b3a9a9b5b3a590b443a2b05240515490a9609460b64095ba53baa3b9b3a9a9b5b3a5b2a3b05254a1a05140515490a96095baa3b9b3a9a9b5b3a5b2a3a13254a1a051a96095baa3b9b3a9a9b5b3a5a132a051a96095baa3b9a9b5b3a5a132a05195baa3b9a9b5b3a5a13295baa3b9a9b5b3a595baa3b9a9b5b3a563a295baa3b9a960a051)) = box21897_0_gram4_run0 := by decide +kernel

private def box21897_0_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_0_gram4_run0.bind (run row21897Orientation.signs 32 0x5431549094604360634095ba53baa3b963b943b9b3a9a9b5b3a590b443a2b05240515490a9609460b64095ba53baa3b9b3a9a9b5b3a5b2a3b05254a1a05140515490a96095baa3b9b3a9a9b5b3a5b2a3a13254a1a051a960))).map Grid.toRows)
private def box21897_0_gram4_run32 : Option (Grid 12) := box21897_0_gram4_run32Rows.map Grid.ofRows
private theorem box21897_0_gram4_run32_eq : (box21897_0_gram4_run0.bind (run row21897Orientation.signs 32 0x5431549094604360634095ba53baa3b963b943b9b3a9a9b5b3a590b443a2b05240515490a9609460b64095ba53baa3b9b3a9a9b5b3a5b2a3b05254a1a05140515490a96095baa3b9b3a9a9b5b3a5b2a3a13254a1a051a960)) = box21897_0_gram4_run32 := by decide +kernel

private def box21897_0_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21897_0_gram4_run32.bind (run row21897Orientation.signs 12 0x5431549094604360634095ba53baa3b963b943b9b3a9a9b5))).map Grid.toRows)
private def box21897_0_gram4_run64 : Option (Grid 12) := box21897_0_gram4_run64Rows.map Grid.ofRows
private theorem box21897_0_gram4_run64_eq : (box21897_0_gram4_run32.bind (run row21897Orientation.signs 12 0x5431549094604360634095ba53baa3b963b943b9b3a9a9b5)) = box21897_0_gram4_run64 := by decide +kernel

private theorem box21897_0_gram4_run : box21897_0_gram2_right.bind (run row21897Orientation.signs 76 0x5431549094604360634095ba53baa3b963b943b9b3a9a9b5b3a590b443a2b05240515490a9609460b64095ba53baa3b9b3a9a9b5b3a5b2a3b05254a1a05140515490a96095baa3b9b3a9a9b5b3a5b2a3a13254a1a051a96095baa3b9b3a9a9b5b3a5a132a051a96095baa3b9a9b5b3a5a132a05195baa3b9a9b5b3a5a13295baa3b9a9b5b3a595baa3b9a9b5b3a563a295baa3b9a960a051) = box21897_0_gram4_run64 :=
  run_from_eq row21897Orientation.signs 32 44 0x5431549094604360634095ba53baa3b963b943b9b3a9a9b5b3a590b443a2b05240515490a9609460b64095ba53baa3b9b3a9a9b5b3a5b2a3b05254a1a05140515490a96095baa3b9b3a9a9b5b3a5b2a3a13254a1a051a96095baa3b9b3a9a9b5b3a5a132a051a96095baa3b9a9b5b3a5a132a05195baa3b9a9b5b3a5a13295baa3b9a9b5b3a595baa3b9a9b5b3a563a295baa3b9a960a051 box21897_0_gram4_run0_eq (run_from_eq row21897Orientation.signs 32 12 0x5431549094604360634095ba53baa3b963b943b9b3a9a9b5b3a590b443a2b05240515490a9609460b64095ba53baa3b9b3a9a9b5b3a5b2a3b05254a1a05140515490a96095baa3b9b3a9a9b5b3a5b2a3a13254a1a051a960 box21897_0_gram4_run32_eq (box21897_0_gram4_run64_eq))

def box21897_0_gram4 : Tree 12 := .close 76 0x5431549094604360634095ba53baa3b963b943b9b3a9a9b5b3a590b443a2b05240515490a9609460b64095ba53baa3b9b3a9a9b5b3a5b2a3b05254a1a05140515490a96095baa3b9b3a9a9b5b3a5b2a3a13254a1a051a96095baa3b9b3a9a9b5b3a5a132a051a96095baa3b9a9b5b3a5a132a05195baa3b9a9b5b3a5a13295baa3b9a9b5b3a595baa3b9a9b5b3a563a295baa3b9a960a051
private theorem box21897_0_gram4_checked : box21897_0_gram4.checkToFrom row21897Orientation.signs (fun _ => false) box21897_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box21897_0_gram4_run (by decide +kernel)

def box21897_0_gram2 : Tree 12 := .split 12 0xa13250212130321073852153753221303210b3a573852153 1 10 (128605150880657) box21897_0_gram3 box21897_0_gram4
private theorem box21897_0_gram2_checked : box21897_0_gram2.checkToFrom row21897Orientation.signs (fun _ => false) box21897_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box21897_0_gram2_run box21897_0_gram2_left_eq box21897_0_gram2_right_eq box21897_0_gram3_checked box21897_0_gram4_checked

def box21897_0_gram0 : Tree 12 := .split 13 0x2130321021532130321021303210215332102153946021303210 3 10 (-104174497601607) box21897_0_gram1 box21897_0_gram2
private theorem box21897_0_gram0_checked : box21897_0_gram0.checkToFrom row21897Orientation.signs (fun _ => false) box21897_0_start = true :=
  Tree.checkToFrom_split_eq box21897_0_gram0_run box21897_0_gram0_left_eq box21897_0_gram0_right_eq box21897_0_gram1_checked box21897_0_gram2_checked

def box21897_0 : CoherenceTree 12 := .box box21897_0_gram0

theorem box21897_0_checked : box21897_0.withAngles row21897Pattern row21897Orientation.signs row21897Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21897Pattern) (s := row21897Orientation.signs) (cuts := row21897Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box21897_0_gram0)
    box21897_0_start_eq box21897_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
