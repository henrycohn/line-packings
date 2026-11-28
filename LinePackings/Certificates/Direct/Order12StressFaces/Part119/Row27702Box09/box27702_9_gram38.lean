module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box09.Bounds

/-! # Gram checks for row 27702 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27702_9_gram38_run : box27702_9_gram37_left.bind (run row27702Orientation.signs 0 0x0) = box27702_9_gram37_left :=
  run_from_zero row27702Orientation.signs 0 box27702_9_gram37_left

private def box27702_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram37_left 0 0 3 11 (-87523916866473) false).map Grid.toRows)
private def box27702_9_gram38_left : Option (Grid 12) := box27702_9_gram38_leftRows.map Grid.ofRows
private theorem box27702_9_gram38_left_eq : splitChild? row27702Orientation.signs box27702_9_gram37_left 0 0 3 11 (-87523916866473) false = box27702_9_gram38_left := by decide +kernel

private def box27702_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram37_left 0 0 3 11 (-87523916866473) true).map Grid.toRows)
private def box27702_9_gram38_right : Option (Grid 12) := box27702_9_gram38_rightRows.map Grid.ofRows
private theorem box27702_9_gram38_right_eq : splitChild? row27702Orientation.signs box27702_9_gram37_left 0 0 3 11 (-87523916866473) true = box27702_9_gram38_right := by decide +kernel

private def box27702_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram38_left.bind (run row27702Orientation.signs 5 0x849363b9a3b898b3ba53))).map Grid.toRows)
private def box27702_9_gram39_run0 : Option (Grid 12) := box27702_9_gram39_run0Rows.map Grid.ofRows
private theorem box27702_9_gram39_run0_eq : (box27702_9_gram38_left.bind (run row27702Orientation.signs 5 0x849363b9a3b898b3ba53)) = box27702_9_gram39_run0 := by decide +kernel

private theorem box27702_9_gram39_run : box27702_9_gram38_left.bind (run row27702Orientation.signs 5 0x849363b9a3b898b3ba53) = box27702_9_gram39_run0 :=
  box27702_9_gram39_run0_eq

private def box27702_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram39_run0 0 0 1 11 (44062660856246) false).map Grid.toRows)
private def box27702_9_gram39_left : Option (Grid 12) := box27702_9_gram39_leftRows.map Grid.ofRows
private theorem box27702_9_gram39_left_eq : splitChild? row27702Orientation.signs box27702_9_gram39_run0 0 0 1 11 (44062660856246) false = box27702_9_gram39_left := by decide +kernel

private def box27702_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram39_run0 0 0 1 11 (44062660856246) true).map Grid.toRows)
private def box27702_9_gram39_right : Option (Grid 12) := box27702_9_gram39_rightRows.map Grid.ofRows
private theorem box27702_9_gram39_right_eq : splitChild? row27702Orientation.signs box27702_9_gram39_run0 0 0 1 11 (44062660856246) true = box27702_9_gram39_right := by decide +kernel

private def box27702_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram39_left.bind (run row27702Orientation.signs 5 0x321021b0b031b04343b1))).map Grid.toRows)
private def box27702_9_gram40_run0 : Option (Grid 12) := box27702_9_gram40_run0Rows.map Grid.ofRows
private theorem box27702_9_gram40_run0_eq : (box27702_9_gram39_left.bind (run row27702Orientation.signs 5 0x321021b0b031b04343b1)) = box27702_9_gram40_run0 := by decide +kernel

private theorem box27702_9_gram40_run : box27702_9_gram39_left.bind (run row27702Orientation.signs 5 0x321021b0b031b04343b1) = box27702_9_gram40_run0 :=
  box27702_9_gram40_run0_eq

private def box27702_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram40_run0 0 0 3 11 (-107516971090035) false).map Grid.toRows)
private def box27702_9_gram40_left : Option (Grid 12) := box27702_9_gram40_leftRows.map Grid.ofRows
private theorem box27702_9_gram40_left_eq : splitChild? row27702Orientation.signs box27702_9_gram40_run0 0 0 3 11 (-107516971090035) false = box27702_9_gram40_left := by decide +kernel

private def box27702_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram40_run0 0 0 3 11 (-107516971090035) true).map Grid.toRows)
private def box27702_9_gram40_right : Option (Grid 12) := box27702_9_gram40_rightRows.map Grid.ofRows
private theorem box27702_9_gram40_right_eq : splitChild? row27702Orientation.signs box27702_9_gram40_run0 0 0 3 11 (-107516971090035) true = box27702_9_gram40_right := by decide +kernel

private def box27702_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram40_left.bind (run row27702Orientation.signs 32 0x21a5a274a4b352b352a3b493a193a283a27373b243b27382a972a472b742974242b132b1b26192419231b421b32153212130321042a791b6a4b3a283526343b2613265b182b152b142b132b1b2612130b72032106132b2613261213032106132326121b0321061b382a38193b263b26121b063b9a9b8a3b8619498b364b391b361b3ba539143b031))).map Grid.toRows)
private def box27702_9_gram41_run0 : Option (Grid 12) := box27702_9_gram41_run0Rows.map Grid.ofRows
private theorem box27702_9_gram41_run0_eq : (box27702_9_gram40_left.bind (run row27702Orientation.signs 32 0x21a5a274a4b352b352a3b493a193a283a27373b243b27382a972a472b742974242b132b1b26192419231b421b32153212130321042a791b6a4b3a283526343b2613265b182b152b142b132b1b2612130b72032106132b2613261213032106132326121b0321061b382a38193b263b26121b063b9a9b8a3b8619498b364b391b361b3ba539143b031)) = box27702_9_gram41_run0 := by decide +kernel

private def box27702_9_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram41_run0.bind (run row27702Orientation.signs 32 0x21a5a274a4b352b352a3b493a193a283a27373b243b27382a972a472b742974242b132b1b26192419231b421b32153212130321042a791b6a4b3a283526343b2613265b182b152b1))).map Grid.toRows)
private def box27702_9_gram41_run32 : Option (Grid 12) := box27702_9_gram41_run32Rows.map Grid.ofRows
private theorem box27702_9_gram41_run32_eq : (box27702_9_gram41_run0.bind (run row27702Orientation.signs 32 0x21a5a274a4b352b352a3b493a193a283a27373b243b27382a972a472b742974242b132b1b26192419231b421b32153212130321042a791b6a4b3a283526343b2613265b182b152b1)) = box27702_9_gram41_run32 := by decide +kernel

private def box27702_9_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram41_run32.bind (run row27702Orientation.signs 4 0x21a5a274a4b352b3))).map Grid.toRows)
private def box27702_9_gram41_run64 : Option (Grid 12) := box27702_9_gram41_run64Rows.map Grid.ofRows
private theorem box27702_9_gram41_run64_eq : (box27702_9_gram41_run32.bind (run row27702Orientation.signs 4 0x21a5a274a4b352b3)) = box27702_9_gram41_run64 := by decide +kernel

private theorem box27702_9_gram41_run : box27702_9_gram40_left.bind (run row27702Orientation.signs 68 0x21a5a274a4b352b352a3b493a193a283a27373b243b27382a972a472b742974242b132b1b26192419231b421b32153212130321042a791b6a4b3a283526343b2613265b182b152b142b132b1b2612130b72032106132b2613261213032106132326121b0321061b382a38193b263b26121b063b9a9b8a3b8619498b364b391b361b3ba539143b031) = box27702_9_gram41_run64 :=
  run_from_eq row27702Orientation.signs 32 36 0x21a5a274a4b352b352a3b493a193a283a27373b243b27382a972a472b742974242b132b1b26192419231b421b32153212130321042a791b6a4b3a283526343b2613265b182b152b142b132b1b2612130b72032106132b2613261213032106132326121b0321061b382a38193b263b26121b063b9a9b8a3b8619498b364b391b361b3ba539143b031 box27702_9_gram41_run0_eq (run_from_eq row27702Orientation.signs 32 4 0x21a5a274a4b352b352a3b493a193a283a27373b243b27382a972a472b742974242b132b1b26192419231b421b32153212130321042a791b6a4b3a283526343b2613265b182b152b1 box27702_9_gram41_run32_eq (box27702_9_gram41_run64_eq))

def box27702_9_gram41 : Tree 12 := .close 68 0x21a5a274a4b352b352a3b493a193a283a27373b243b27382a972a472b742974242b132b1b26192419231b421b32153212130321042a791b6a4b3a283526343b2613265b182b152b142b132b1b2612130b72032106132b2613261213032106132326121b0321061b382a38193b263b26121b063b9a9b8a3b8619498b364b391b361b3ba539143b031
private theorem box27702_9_gram41_checked : box27702_9_gram41.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram40_left = true :=
  Tree.checkToFrom_close_eq box27702_9_gram41_run (by decide +kernel)

private def box27702_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram40_right.bind (run row27702Orientation.signs 13 0x312032b992b6b263b26121b0b21063b9619464b391b39143b031))).map Grid.toRows)
private def box27702_9_gram42_run0 : Option (Grid 12) := box27702_9_gram42_run0Rows.map Grid.ofRows
private theorem box27702_9_gram42_run0_eq : (box27702_9_gram40_right.bind (run row27702Orientation.signs 13 0x312032b992b6b263b26121b0b21063b9619464b391b39143b031)) = box27702_9_gram42_run0 := by decide +kernel

private theorem box27702_9_gram42_run : box27702_9_gram40_right.bind (run row27702Orientation.signs 13 0x312032b992b6b263b26121b0b21063b9619464b391b39143b031) = box27702_9_gram42_run0 :=
  box27702_9_gram42_run0_eq

def box27702_9_gram42 : Tree 12 := .close 13 0x312032b992b6b263b26121b0b21063b9619464b391b39143b031
private theorem box27702_9_gram42_checked : box27702_9_gram42.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram40_right = true :=
  Tree.checkToFrom_close_eq box27702_9_gram42_run (by decide +kernel)

def box27702_9_gram40 : Tree 12 := .split 5 0x321021b0b031b04343b1 3 11 (-107516971090035) box27702_9_gram41 box27702_9_gram42
private theorem box27702_9_gram40_checked : box27702_9_gram40.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram39_left = true :=
  Tree.checkToFrom_split_eq box27702_9_gram40_run box27702_9_gram40_left_eq box27702_9_gram40_right_eq box27702_9_gram41_checked box27702_9_gram42_checked

private def box27702_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram39_right.bind (run row27702Orientation.signs 1 0xb041))).map Grid.toRows)
private def box27702_9_gram43_run0 : Option (Grid 12) := box27702_9_gram43_run0Rows.map Grid.ofRows
private theorem box27702_9_gram43_run0_eq : (box27702_9_gram39_right.bind (run row27702Orientation.signs 1 0xb041)) = box27702_9_gram43_run0 := by decide +kernel

private theorem box27702_9_gram43_run : box27702_9_gram39_right.bind (run row27702Orientation.signs 1 0xb041) = box27702_9_gram43_run0 :=
  box27702_9_gram43_run0_eq

private def box27702_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram43_run0 0 0 3 11 (-107516971090035) false).map Grid.toRows)
private def box27702_9_gram43_left : Option (Grid 12) := box27702_9_gram43_leftRows.map Grid.ofRows
private theorem box27702_9_gram43_left_eq : splitChild? row27702Orientation.signs box27702_9_gram43_run0 0 0 3 11 (-107516971090035) false = box27702_9_gram43_left := by decide +kernel

private def box27702_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram43_run0 0 0 3 11 (-107516971090035) true).map Grid.toRows)
private def box27702_9_gram43_right : Option (Grid 12) := box27702_9_gram43_rightRows.map Grid.ofRows
private theorem box27702_9_gram43_right_eq : splitChild? row27702Orientation.signs box27702_9_gram43_run0 0 0 3 11 (-107516971090035) true = box27702_9_gram43_right := by decide +kernel

private def box27702_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram43_left.bind (run row27702Orientation.signs 5 0x63b9a3b898b361b3ba53))).map Grid.toRows)
private def box27702_9_gram44_run0 : Option (Grid 12) := box27702_9_gram44_run0Rows.map Grid.ofRows
private theorem box27702_9_gram44_run0_eq : (box27702_9_gram43_left.bind (run row27702Orientation.signs 5 0x63b9a3b898b361b3ba53)) = box27702_9_gram44_run0 := by decide +kernel

private theorem box27702_9_gram44_run : box27702_9_gram43_left.bind (run row27702Orientation.signs 5 0x63b9a3b898b361b3ba53) = box27702_9_gram44_run0 :=
  box27702_9_gram44_run0_eq

private def box27702_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram44_run0 0 0 1 11 (54435287853412) false).map Grid.toRows)
private def box27702_9_gram44_left : Option (Grid 12) := box27702_9_gram44_leftRows.map Grid.ofRows
private theorem box27702_9_gram44_left_eq : splitChild? row27702Orientation.signs box27702_9_gram44_run0 0 0 1 11 (54435287853412) false = box27702_9_gram44_left := by decide +kernel

private def box27702_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram44_run0 0 0 1 11 (54435287853412) true).map Grid.toRows)
private def box27702_9_gram44_right : Option (Grid 12) := box27702_9_gram44_rightRows.map Grid.ofRows
private theorem box27702_9_gram44_right_eq : splitChild? row27702Orientation.signs box27702_9_gram44_run0 0 0 1 11 (54435287853412) true = box27702_9_gram44_right := by decide +kernel

private def box27702_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram44_left.bind (run row27702Orientation.signs 32 0xa274a4b3ba53a253a47253b152b142b1b261532121b0321042a7a25352b1b261326152b021b061b36193b263321091b3b26121b091b86184a4b364b384b143b150b1b031))).map Grid.toRows)
private def box27702_9_gram45_run0 : Option (Grid 12) := box27702_9_gram45_run0Rows.map Grid.ofRows
private theorem box27702_9_gram45_run0_eq : (box27702_9_gram44_left.bind (run row27702Orientation.signs 32 0xa274a4b3ba53a253a47253b152b142b1b261532121b0321042a7a25352b1b261326152b021b061b36193b263321091b3b26121b091b86184a4b364b384b143b150b1b031)) = box27702_9_gram45_run0 := by decide +kernel

private def box27702_9_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram45_run0.bind (run row27702Orientation.signs 2 0xa274a4b3))).map Grid.toRows)
private def box27702_9_gram45_run32 : Option (Grid 12) := box27702_9_gram45_run32Rows.map Grid.ofRows
private theorem box27702_9_gram45_run32_eq : (box27702_9_gram45_run0.bind (run row27702Orientation.signs 2 0xa274a4b3)) = box27702_9_gram45_run32 := by decide +kernel

private theorem box27702_9_gram45_run : box27702_9_gram44_left.bind (run row27702Orientation.signs 34 0xa274a4b3ba53a253a47253b152b142b1b261532121b0321042a7a25352b1b261326152b021b061b36193b263321091b3b26121b091b86184a4b364b384b143b150b1b031) = box27702_9_gram45_run32 :=
  run_from_eq row27702Orientation.signs 32 2 0xa274a4b3ba53a253a47253b152b142b1b261532121b0321042a7a25352b1b261326152b021b061b36193b263321091b3b26121b091b86184a4b364b384b143b150b1b031 box27702_9_gram45_run0_eq (box27702_9_gram45_run32_eq)

def box27702_9_gram45 : Tree 12 := .close 34 0xa274a4b3ba53a253a47253b152b142b1b261532121b0321042a7a25352b1b261326152b021b061b36193b263321091b3b26121b091b86184a4b364b384b143b150b1b031
private theorem box27702_9_gram45_checked : box27702_9_gram45.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram44_left = true :=
  Tree.checkToFrom_close_eq box27702_9_gram45_run (by decide +kernel)

private def box27702_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram44_right.bind (run row27702Orientation.signs 7 0x321021b0b03191b881b384b1b041))).map Grid.toRows)
private def box27702_9_gram46_run0 : Option (Grid 12) := box27702_9_gram46_run0Rows.map Grid.ofRows
private theorem box27702_9_gram46_run0_eq : (box27702_9_gram44_right.bind (run row27702Orientation.signs 7 0x321021b0b03191b881b384b1b041)) = box27702_9_gram46_run0 := by decide +kernel

private theorem box27702_9_gram46_run : box27702_9_gram44_right.bind (run row27702Orientation.signs 7 0x321021b0b03191b881b384b1b041) = box27702_9_gram46_run0 :=
  box27702_9_gram46_run0_eq

private def box27702_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram46_run0 0 0 3 11 (-117513498201816) false).map Grid.toRows)
private def box27702_9_gram46_left : Option (Grid 12) := box27702_9_gram46_leftRows.map Grid.ofRows
private theorem box27702_9_gram46_left_eq : splitChild? row27702Orientation.signs box27702_9_gram46_run0 0 0 3 11 (-117513498201816) false = box27702_9_gram46_left := by decide +kernel

private def box27702_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram46_run0 0 0 3 11 (-117513498201816) true).map Grid.toRows)
private def box27702_9_gram46_right : Option (Grid 12) := box27702_9_gram46_rightRows.map Grid.ofRows
private theorem box27702_9_gram46_right_eq : splitChild? row27702Orientation.signs box27702_9_gram46_run0 0 0 3 11 (-117513498201816) true = box27702_9_gram46_right := by decide +kernel

private def box27702_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram46_left.bind (run row27702Orientation.signs 32 0x32a5a274a4b3ba53a253a47253b143b1a2b152b142b1ba81b261534152b021b0b490a1b861b381939083b26354b143b1b261549063b961b9a3b86198a1b598b391b39083ba5380b150b1b031))).map Grid.toRows)
private def box27702_9_gram47_run0 : Option (Grid 12) := box27702_9_gram47_run0Rows.map Grid.ofRows
private theorem box27702_9_gram47_run0_eq : (box27702_9_gram46_left.bind (run row27702Orientation.signs 32 0x32a5a274a4b3ba53a253a47253b143b1a2b152b142b1ba81b261534152b021b0b490a1b861b381939083b26354b143b1b261549063b961b9a3b86198a1b598b391b39083ba5380b150b1b031)) = box27702_9_gram47_run0 := by decide +kernel

private def box27702_9_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram47_run0.bind (run row27702Orientation.signs 6 0x32a5a274a4b3ba53a253a472))).map Grid.toRows)
private def box27702_9_gram47_run32 : Option (Grid 12) := box27702_9_gram47_run32Rows.map Grid.ofRows
private theorem box27702_9_gram47_run32_eq : (box27702_9_gram47_run0.bind (run row27702Orientation.signs 6 0x32a5a274a4b3ba53a253a472)) = box27702_9_gram47_run32 := by decide +kernel

private theorem box27702_9_gram47_run : box27702_9_gram46_left.bind (run row27702Orientation.signs 38 0x32a5a274a4b3ba53a253a47253b143b1a2b152b142b1ba81b261534152b021b0b490a1b861b381939083b26354b143b1b261549063b961b9a3b86198a1b598b391b39083ba5380b150b1b031) = box27702_9_gram47_run32 :=
  run_from_eq row27702Orientation.signs 32 6 0x32a5a274a4b3ba53a253a47253b143b1a2b152b142b1ba81b261534152b021b0b490a1b861b381939083b26354b143b1b261549063b961b9a3b86198a1b598b391b39083ba5380b150b1b031 box27702_9_gram47_run0_eq (box27702_9_gram47_run32_eq)

def box27702_9_gram47 : Tree 12 := .close 38 0x32a5a274a4b3ba53a253a47253b143b1a2b152b142b1ba81b261534152b021b0b490a1b861b381939083b26354b143b1b261549063b961b9a3b86198a1b598b391b39083ba5380b150b1b031
private theorem box27702_9_gram47_checked : box27702_9_gram47.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram46_left = true :=
  Tree.checkToFrom_close_eq box27702_9_gram47_run (by decide +kernel)

private def box27702_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram46_right.bind (run row27702Orientation.signs 17 0x42a7a25352b142b132b1b261526121b0a4b861b565b361b38493ba5353b143b1b031))).map Grid.toRows)
private def box27702_9_gram48_run0 : Option (Grid 12) := box27702_9_gram48_run0Rows.map Grid.ofRows
private theorem box27702_9_gram48_run0_eq : (box27702_9_gram46_right.bind (run row27702Orientation.signs 17 0x42a7a25352b142b132b1b261526121b0a4b861b565b361b38493ba5353b143b1b031)) = box27702_9_gram48_run0 := by decide +kernel

private theorem box27702_9_gram48_run : box27702_9_gram46_right.bind (run row27702Orientation.signs 17 0x42a7a25352b142b132b1b261526121b0a4b861b565b361b38493ba5353b143b1b031) = box27702_9_gram48_run0 :=
  box27702_9_gram48_run0_eq

def box27702_9_gram48 : Tree 12 := .close 17 0x42a7a25352b142b132b1b261526121b0a4b861b565b361b38493ba5353b143b1b031
private theorem box27702_9_gram48_checked : box27702_9_gram48.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram46_right = true :=
  Tree.checkToFrom_close_eq box27702_9_gram48_run (by decide +kernel)

def box27702_9_gram46 : Tree 12 := .split 7 0x321021b0b03191b881b384b1b041 3 11 (-117513498201816) box27702_9_gram47 box27702_9_gram48
private theorem box27702_9_gram46_checked : box27702_9_gram46.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram44_right = true :=
  Tree.checkToFrom_split_eq box27702_9_gram46_run box27702_9_gram46_left_eq box27702_9_gram46_right_eq box27702_9_gram47_checked box27702_9_gram48_checked

def box27702_9_gram44 : Tree 12 := .split 5 0x63b9a3b898b361b3ba53 1 11 (54435287853412) box27702_9_gram45 box27702_9_gram46
private theorem box27702_9_gram44_checked : box27702_9_gram44.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram43_left = true :=
  Tree.checkToFrom_split_eq box27702_9_gram44_run box27702_9_gram44_left_eq box27702_9_gram44_right_eq box27702_9_gram45_checked box27702_9_gram46_checked

private def box27702_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram43_right.bind (run row27702Orientation.signs 32 0x42a7a2b5ba858563ba3286b185b165b152b142b132b1b2615261b23121303210a4b8ba8565b3a2b38563b1638163613286b185b184b15361b261326121303210ba8581632163613286b185b1326121303210816321633261321061b3856321b063b961b565b353b1b031))).map Grid.toRows)
private def box27702_9_gram49_run0 : Option (Grid 12) := box27702_9_gram49_run0Rows.map Grid.ofRows
private theorem box27702_9_gram49_run0_eq : (box27702_9_gram43_right.bind (run row27702Orientation.signs 32 0x42a7a2b5ba858563ba3286b185b165b152b142b132b1b2615261b23121303210a4b8ba8565b3a2b38563b1638163613286b185b184b15361b261326121303210ba8581632163613286b185b1326121303210816321633261321061b3856321b063b961b565b353b1b031)) = box27702_9_gram49_run0 := by decide +kernel

private def box27702_9_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram49_run0.bind (run row27702Orientation.signs 21 0x42a7a2b5ba858563ba3286b185b165b152b142b132b1b2615261b23121303210a4b8ba8565b3a2b38563))).map Grid.toRows)
private def box27702_9_gram49_run32 : Option (Grid 12) := box27702_9_gram49_run32Rows.map Grid.ofRows
private theorem box27702_9_gram49_run32_eq : (box27702_9_gram49_run0.bind (run row27702Orientation.signs 21 0x42a7a2b5ba858563ba3286b185b165b152b142b132b1b2615261b23121303210a4b8ba8565b3a2b38563)) = box27702_9_gram49_run32 := by decide +kernel

private theorem box27702_9_gram49_run : box27702_9_gram43_right.bind (run row27702Orientation.signs 53 0x42a7a2b5ba858563ba3286b185b165b152b142b132b1b2615261b23121303210a4b8ba8565b3a2b38563b1638163613286b185b184b15361b261326121303210ba8581632163613286b185b1326121303210816321633261321061b3856321b063b961b565b353b1b031) = box27702_9_gram49_run32 :=
  run_from_eq row27702Orientation.signs 32 21 0x42a7a2b5ba858563ba3286b185b165b152b142b132b1b2615261b23121303210a4b8ba8565b3a2b38563b1638163613286b185b184b15361b261326121303210ba8581632163613286b185b1326121303210816321633261321061b3856321b063b961b565b353b1b031 box27702_9_gram49_run0_eq (box27702_9_gram49_run32_eq)

def box27702_9_gram49 : Tree 12 := .close 53 0x42a7a2b5ba858563ba3286b185b165b152b142b132b1b2615261b23121303210a4b8ba8565b3a2b38563b1638163613286b185b184b15361b261326121303210ba8581632163613286b185b1326121303210816321633261321061b3856321b063b961b565b353b1b031
private theorem box27702_9_gram49_checked : box27702_9_gram49.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram43_right = true :=
  Tree.checkToFrom_close_eq box27702_9_gram49_run (by decide +kernel)

def box27702_9_gram43 : Tree 12 := .split 1 0xb041 3 11 (-107516971090035) box27702_9_gram44 box27702_9_gram49
private theorem box27702_9_gram43_checked : box27702_9_gram43.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram39_right = true :=
  Tree.checkToFrom_split_eq box27702_9_gram43_run box27702_9_gram43_left_eq box27702_9_gram43_right_eq box27702_9_gram44_checked box27702_9_gram49_checked

def box27702_9_gram39 : Tree 12 := .split 5 0x849363b9a3b898b3ba53 1 11 (44062660856246) box27702_9_gram40 box27702_9_gram43
private theorem box27702_9_gram39_checked : box27702_9_gram39.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram38_left = true :=
  Tree.checkToFrom_split_eq box27702_9_gram39_run box27702_9_gram39_left_eq box27702_9_gram39_right_eq box27702_9_gram40_checked box27702_9_gram43_checked

private def box27702_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram38_right.bind (run row27702Orientation.signs 32 0xb162613232b1b261b2312130321063b9b1632163613232b1b231b3212130321063b9b386619461b3b26332b16431b2312130321063b932b6b296b3862130321063b992b632b6b386619464b361b321b0b21086b963b9b38661b5b09498b365b39143b031403163b943b9b04343b1))).map Grid.toRows)
private def box27702_9_gram50_run0 : Option (Grid 12) := box27702_9_gram50_run0Rows.map Grid.ofRows
private theorem box27702_9_gram50_run0_eq : (box27702_9_gram38_right.bind (run row27702Orientation.signs 32 0xb162613232b1b261b2312130321063b9b1632163613232b1b231b3212130321063b9b386619461b3b26332b16431b2312130321063b932b6b296b3862130321063b992b632b6b386619464b361b321b0b21086b963b9b38661b5b09498b365b39143b031403163b943b9b04343b1)) = box27702_9_gram50_run0 := by decide +kernel

private def box27702_9_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram50_run0.bind (run row27702Orientation.signs 23 0xb162613232b1b261b2312130321063b9b1632163613232b1b231b3212130321063b9b386619461b3b26332b16431))).map Grid.toRows)
private def box27702_9_gram50_run32 : Option (Grid 12) := box27702_9_gram50_run32Rows.map Grid.ofRows
private theorem box27702_9_gram50_run32_eq : (box27702_9_gram50_run0.bind (run row27702Orientation.signs 23 0xb162613232b1b261b2312130321063b9b1632163613232b1b231b3212130321063b9b386619461b3b26332b16431)) = box27702_9_gram50_run32 := by decide +kernel

private theorem box27702_9_gram50_run : box27702_9_gram38_right.bind (run row27702Orientation.signs 55 0xb162613232b1b261b2312130321063b9b1632163613232b1b231b3212130321063b9b386619461b3b26332b16431b2312130321063b932b6b296b3862130321063b992b632b6b386619464b361b321b0b21086b963b9b38661b5b09498b365b39143b031403163b943b9b04343b1) = box27702_9_gram50_run32 :=
  run_from_eq row27702Orientation.signs 32 23 0xb162613232b1b261b2312130321063b9b1632163613232b1b231b3212130321063b9b386619461b3b26332b16431b2312130321063b932b6b296b3862130321063b992b632b6b386619464b361b321b0b21086b963b9b38661b5b09498b365b39143b031403163b943b9b04343b1 box27702_9_gram50_run0_eq (box27702_9_gram50_run32_eq)

def box27702_9_gram50 : Tree 12 := .close 55 0xb162613232b1b261b2312130321063b9b1632163613232b1b231b3212130321063b9b386619461b3b26332b16431b2312130321063b932b6b296b3862130321063b992b632b6b386619464b361b321b0b21086b963b9b38661b5b09498b365b39143b031403163b943b9b04343b1
private theorem box27702_9_gram50_checked : box27702_9_gram50.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram38_right = true :=
  Tree.checkToFrom_close_eq box27702_9_gram50_run (by decide +kernel)

def box27702_9_gram38 : Tree 12 := .split 0 0x0 3 11 (-87523916866473) box27702_9_gram39 box27702_9_gram50
theorem box27702_9_gram38_checked : box27702_9_gram38.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram37_left = true :=
  Tree.checkToFrom_split_eq box27702_9_gram38_run box27702_9_gram38_left_eq box27702_9_gram38_right_eq box27702_9_gram39_checked box27702_9_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
