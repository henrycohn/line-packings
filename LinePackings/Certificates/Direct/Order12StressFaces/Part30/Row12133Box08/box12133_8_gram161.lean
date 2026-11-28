module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box08.Bounds

/-! # Gram checks for row 12133 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_8_gram161_run : box12133_8_gram160_left.bind (run row12133Orientation.signs 0 0x0) = box12133_8_gram160_left :=
  run_from_zero row12133Orientation.signs 0 box12133_8_gram160_left

private def box12133_8_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram160_left 0 0 4 8 (60686629454510) false).map Grid.toRows)
private def box12133_8_gram161_left : Option (Grid 12) := box12133_8_gram161_leftRows.map Grid.ofRows
private theorem box12133_8_gram161_left_eq : splitChild? row12133Orientation.signs box12133_8_gram160_left 0 0 4 8 (60686629454510) false = box12133_8_gram161_left := by decide +kernel

private def box12133_8_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram160_left 0 0 4 8 (60686629454510) true).map Grid.toRows)
private def box12133_8_gram161_right : Option (Grid 12) := box12133_8_gram161_rightRows.map Grid.ofRows
private theorem box12133_8_gram161_right_eq : splitChild? row12133Orientation.signs box12133_8_gram160_left 0 0 4 8 (60686629454510) true = box12133_8_gram161_right := by decide +kernel

private def box12133_8_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram161_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_8_gram162_run0 : Option (Grid 12) := box12133_8_gram162_run0Rows.map Grid.ofRows
private theorem box12133_8_gram162_run0_eq : (box12133_8_gram161_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_8_gram162_run0 := by decide +kernel

private theorem box12133_8_gram162_run : box12133_8_gram161_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_8_gram162_run0 :=
  box12133_8_gram162_run0_eq

private def box12133_8_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram162_run0 0 0 1 10 (91561698861648) false).map Grid.toRows)
private def box12133_8_gram162_left : Option (Grid 12) := box12133_8_gram162_leftRows.map Grid.ofRows
private theorem box12133_8_gram162_left_eq : splitChild? row12133Orientation.signs box12133_8_gram162_run0 0 0 1 10 (91561698861648) false = box12133_8_gram162_left := by decide +kernel

private def box12133_8_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram162_run0 0 0 1 10 (91561698861648) true).map Grid.toRows)
private def box12133_8_gram162_right : Option (Grid 12) := box12133_8_gram162_rightRows.map Grid.ofRows
private theorem box12133_8_gram162_right_eq : splitChild? row12133Orientation.signs box12133_8_gram162_run0 0 0 1 10 (91561698861648) true = box12133_8_gram162_right := by decide +kernel

private theorem box12133_8_gram163_run : box12133_8_gram162_left.bind (run row12133Orientation.signs 0 0x0) = box12133_8_gram162_left :=
  run_from_zero row12133Orientation.signs 0 box12133_8_gram162_left

private def box12133_8_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram162_left 0 0 1 8 (139403343787288) false).map Grid.toRows)
private def box12133_8_gram163_left : Option (Grid 12) := box12133_8_gram163_leftRows.map Grid.ofRows
private theorem box12133_8_gram163_left_eq : splitChild? row12133Orientation.signs box12133_8_gram162_left 0 0 1 8 (139403343787288) false = box12133_8_gram163_left := by decide +kernel

private def box12133_8_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram162_left 0 0 1 8 (139403343787288) true).map Grid.toRows)
private def box12133_8_gram163_right : Option (Grid 12) := box12133_8_gram163_rightRows.map Grid.ofRows
private theorem box12133_8_gram163_right_eq : splitChild? row12133Orientation.signs box12133_8_gram162_left 0 0 1 8 (139403343787288) true = box12133_8_gram163_right := by decide +kernel

private def box12133_8_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram163_left.bind (run row12133Orientation.signs 8 0x509890819031b1989384938143818031))).map Grid.toRows)
private def box12133_8_gram164_run0 : Option (Grid 12) := box12133_8_gram164_run0Rows.map Grid.ofRows
private theorem box12133_8_gram164_run0_eq : (box12133_8_gram163_left.bind (run row12133Orientation.signs 8 0x509890819031b1989384938143818031)) = box12133_8_gram164_run0 := by decide +kernel

private theorem box12133_8_gram164_run : box12133_8_gram163_left.bind (run row12133Orientation.signs 8 0x509890819031b1989384938143818031) = box12133_8_gram164_run0 :=
  box12133_8_gram164_run0_eq

private def box12133_8_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram164_run0 0 0 4 8 (41458831926301) false).map Grid.toRows)
private def box12133_8_gram164_left : Option (Grid 12) := box12133_8_gram164_leftRows.map Grid.ofRows
private theorem box12133_8_gram164_left_eq : splitChild? row12133Orientation.signs box12133_8_gram164_run0 0 0 4 8 (41458831926301) false = box12133_8_gram164_left := by decide +kernel

private def box12133_8_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram164_run0 0 0 4 8 (41458831926301) true).map Grid.toRows)
private def box12133_8_gram164_right : Option (Grid 12) := box12133_8_gram164_rightRows.map Grid.ofRows
private theorem box12133_8_gram164_right_eq : splitChild? row12133Orientation.signs box12133_8_gram164_run0 0 0 4 8 (41458831926301) true = box12133_8_gram164_right := by decide +kernel

private def box12133_8_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram164_left.bind (run row12133Orientation.signs 10 0x51a454b8b58051b8b498b198b098918490844081))).map Grid.toRows)
private def box12133_8_gram165_run0 : Option (Grid 12) := box12133_8_gram165_run0Rows.map Grid.ofRows
private theorem box12133_8_gram165_run0_eq : (box12133_8_gram164_left.bind (run row12133Orientation.signs 10 0x51a454b8b58051b8b498b198b098918490844081)) = box12133_8_gram165_run0 := by decide +kernel

private theorem box12133_8_gram165_run : box12133_8_gram164_left.bind (run row12133Orientation.signs 10 0x51a454b8b58051b8b498b198b098918490844081) = box12133_8_gram165_run0 :=
  box12133_8_gram165_run0_eq

private def box12133_8_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram165_run0 0 0 1 10 (80006588117722) false).map Grid.toRows)
private def box12133_8_gram165_left : Option (Grid 12) := box12133_8_gram165_leftRows.map Grid.ofRows
private theorem box12133_8_gram165_left_eq : splitChild? row12133Orientation.signs box12133_8_gram165_run0 0 0 1 10 (80006588117722) false = box12133_8_gram165_left := by decide +kernel

private def box12133_8_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram165_run0 0 0 1 10 (80006588117722) true).map Grid.toRows)
private def box12133_8_gram165_right : Option (Grid 12) := box12133_8_gram165_rightRows.map Grid.ofRows
private theorem box12133_8_gram165_right_eq : splitChild? row12133Orientation.signs box12133_8_gram165_run0 0 0 1 10 (80006588117722) true = box12133_8_gram165_right := by decide +kernel

private def box12133_8_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram165_left.bind (run row12133Orientation.signs 11 0x54b8ba85b5a1ba85b5a151a9ba85ba81a941a841a041))).map Grid.toRows)
private def box12133_8_gram166_run0 : Option (Grid 12) := box12133_8_gram166_run0Rows.map Grid.ofRows
private theorem box12133_8_gram166_run0_eq : (box12133_8_gram165_left.bind (run row12133Orientation.signs 11 0x54b8ba85b5a1ba85b5a151a9ba85ba81a941a841a041)) = box12133_8_gram166_run0 := by decide +kernel

private theorem box12133_8_gram166_run : box12133_8_gram165_left.bind (run row12133Orientation.signs 11 0x54b8ba85b5a1ba85b5a151a9ba85ba81a941a841a041) = box12133_8_gram166_run0 :=
  box12133_8_gram166_run0_eq

private def box12133_8_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram166_run0 0 0 1 8 (128118433368351) false).map Grid.toRows)
private def box12133_8_gram166_left : Option (Grid 12) := box12133_8_gram166_leftRows.map Grid.ofRows
private theorem box12133_8_gram166_left_eq : splitChild? row12133Orientation.signs box12133_8_gram166_run0 0 0 1 8 (128118433368351) false = box12133_8_gram166_left := by decide +kernel

private def box12133_8_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram166_run0 0 0 1 8 (128118433368351) true).map Grid.toRows)
private def box12133_8_gram166_right : Option (Grid 12) := box12133_8_gram166_rightRows.map Grid.ofRows
private theorem box12133_8_gram166_right_eq : splitChild? row12133Orientation.signs box12133_8_gram166_run0 0 0 1 8 (128118433368351) true = box12133_8_gram166_right := by decide +kernel

private def box12133_8_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram166_left.bind (run row12133Orientation.signs 32 0x402142b021b0b490b480b1802130b2104210321021ba90b8ba85a285b052b5a1b2a1ba81a251a8908240421050a951b8b198b09842a5ba859084b5a1ba81a08190814081a8418031))).map Grid.toRows)
private def box12133_8_gram167_run0 : Option (Grid 12) := box12133_8_gram167_run0Rows.map Grid.ofRows
private theorem box12133_8_gram167_run0_eq : (box12133_8_gram166_left.bind (run row12133Orientation.signs 32 0x402142b021b0b490b480b1802130b2104210321021ba90b8ba85a285b052b5a1b2a1ba81a251a8908240421050a951b8b198b09842a5ba859084b5a1ba81a08190814081a8418031)) = box12133_8_gram167_run0 := by decide +kernel

private def box12133_8_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram167_run0.bind (run row12133Orientation.signs 4 0x402142b021b0b490))).map Grid.toRows)
private def box12133_8_gram167_run32 : Option (Grid 12) := box12133_8_gram167_run32Rows.map Grid.ofRows
private theorem box12133_8_gram167_run32_eq : (box12133_8_gram167_run0.bind (run row12133Orientation.signs 4 0x402142b021b0b490)) = box12133_8_gram167_run32 := by decide +kernel

private theorem box12133_8_gram167_run : box12133_8_gram166_left.bind (run row12133Orientation.signs 36 0x402142b021b0b490b480b1802130b2104210321021ba90b8ba85a285b052b5a1b2a1ba81a251a8908240421050a951b8b198b09842a5ba859084b5a1ba81a08190814081a8418031) = box12133_8_gram167_run32 :=
  run_from_eq row12133Orientation.signs 32 4 0x402142b021b0b490b480b1802130b2104210321021ba90b8ba85a285b052b5a1b2a1ba81a251a8908240421050a951b8b198b09842a5ba859084b5a1ba81a08190814081a8418031 box12133_8_gram167_run0_eq (box12133_8_gram167_run32_eq)

def box12133_8_gram167 : Tree 12 := .close 36 0x402142b021b0b490b480b1802130b2104210321021ba90b8ba85a285b052b5a1b2a1ba81a251a8908240421050a951b8b198b09842a5ba859084b5a1ba81a08190814081a8418031
private theorem box12133_8_gram167_checked : box12133_8_gram167.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram166_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram167_run (by decide +kernel)

private def box12133_8_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram166_right.bind (run row12133Orientation.signs 16 0xb052b5a1b2a150a1ba81a251a04151b8b198b0985098ba8590814081a8418031))).map Grid.toRows)
private def box12133_8_gram168_run0 : Option (Grid 12) := box12133_8_gram168_run0Rows.map Grid.ofRows
private theorem box12133_8_gram168_run0_eq : (box12133_8_gram166_right.bind (run row12133Orientation.signs 16 0xb052b5a1b2a150a1ba81a251a04151b8b198b0985098ba8590814081a8418031)) = box12133_8_gram168_run0 := by decide +kernel

private theorem box12133_8_gram168_run : box12133_8_gram166_right.bind (run row12133Orientation.signs 16 0xb052b5a1b2a150a1ba81a251a04151b8b198b0985098ba8590814081a8418031) = box12133_8_gram168_run0 :=
  box12133_8_gram168_run0_eq

def box12133_8_gram168 : Tree 12 := .close 16 0xb052b5a1b2a150a1ba81a251a04151b8b198b0985098ba8590814081a8418031
private theorem box12133_8_gram168_checked : box12133_8_gram168.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram166_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram168_run (by decide +kernel)

def box12133_8_gram166 : Tree 12 := .split 11 0x54b8ba85b5a1ba85b5a151a9ba85ba81a941a841a041 1 8 (128118433368351) box12133_8_gram167 box12133_8_gram168
private theorem box12133_8_gram166_checked : box12133_8_gram166.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram165_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram166_run box12133_8_gram166_left_eq box12133_8_gram166_right_eq box12133_8_gram167_checked box12133_8_gram168_checked

private def box12133_8_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram165_right.bind (run row12133Orientation.signs 18 0x324042a5ba8551a454b8b5a1ba85b5a14251ba85b5a154a151a9ba85ba81a941a841a041))).map Grid.toRows)
private def box12133_8_gram169_run0 : Option (Grid 12) := box12133_8_gram169_run0Rows.map Grid.ofRows
private theorem box12133_8_gram169_run0_eq : (box12133_8_gram165_right.bind (run row12133Orientation.signs 18 0x324042a5ba8551a454b8b5a1ba85b5a14251ba85b5a154a151a9ba85ba81a941a841a041)) = box12133_8_gram169_run0 := by decide +kernel

private theorem box12133_8_gram169_run : box12133_8_gram165_right.bind (run row12133Orientation.signs 18 0x324042a5ba8551a454b8b5a1ba85b5a14251ba85b5a154a151a9ba85ba81a941a841a041) = box12133_8_gram169_run0 :=
  box12133_8_gram169_run0_eq

private def box12133_8_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram169_run0 0 0 1 8 (128118433368351) false).map Grid.toRows)
private def box12133_8_gram169_left : Option (Grid 12) := box12133_8_gram169_leftRows.map Grid.ofRows
private theorem box12133_8_gram169_left_eq : splitChild? row12133Orientation.signs box12133_8_gram169_run0 0 0 1 8 (128118433368351) false = box12133_8_gram169_left := by decide +kernel

private def box12133_8_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram169_run0 0 0 1 8 (128118433368351) true).map Grid.toRows)
private def box12133_8_gram169_right : Option (Grid 12) := box12133_8_gram169_rightRows.map Grid.ofRows
private theorem box12133_8_gram169_right_eq : splitChild? row12133Orientation.signs box12133_8_gram169_run0 0 0 1 8 (128118433368351) true = box12133_8_gram169_right := by decide +kernel

private def box12133_8_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram169_left.bind (run row12133Orientation.signs 22 0xb32121b0b1802130321021bab198b098ba859084b052b5a1b2a150a1ba81a08190814081a251a84180312130))).map Grid.toRows)
private def box12133_8_gram170_run0 : Option (Grid 12) := box12133_8_gram170_run0Rows.map Grid.ofRows
private theorem box12133_8_gram170_run0_eq : (box12133_8_gram169_left.bind (run row12133Orientation.signs 22 0xb32121b0b1802130321021bab198b098ba859084b052b5a1b2a150a1ba81a08190814081a251a84180312130)) = box12133_8_gram170_run0 := by decide +kernel

private theorem box12133_8_gram170_run : box12133_8_gram169_left.bind (run row12133Orientation.signs 22 0xb32121b0b1802130321021bab198b098ba859084b052b5a1b2a150a1ba81a08190814081a251a84180312130) = box12133_8_gram170_run0 :=
  box12133_8_gram170_run0_eq

def box12133_8_gram170 : Tree 12 := .close 22 0xb32121b0b1802130321021bab198b098ba859084b052b5a1b2a150a1ba81a08190814081a251a84180312130
private theorem box12133_8_gram170_checked : box12133_8_gram170.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram169_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram170_run (by decide +kernel)

private def box12133_8_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram169_right.bind (run row12133Orientation.signs 12 0x90b8b052b5a1b2a150a1ba81a0819081a251a84180312130))).map Grid.toRows)
private def box12133_8_gram171_run0 : Option (Grid 12) := box12133_8_gram171_run0Rows.map Grid.ofRows
private theorem box12133_8_gram171_run0_eq : (box12133_8_gram169_right.bind (run row12133Orientation.signs 12 0x90b8b052b5a1b2a150a1ba81a0819081a251a84180312130)) = box12133_8_gram171_run0 := by decide +kernel

private theorem box12133_8_gram171_run : box12133_8_gram169_right.bind (run row12133Orientation.signs 12 0x90b8b052b5a1b2a150a1ba81a0819081a251a84180312130) = box12133_8_gram171_run0 :=
  box12133_8_gram171_run0_eq

def box12133_8_gram171 : Tree 12 := .close 12 0x90b8b052b5a1b2a150a1ba81a0819081a251a84180312130
private theorem box12133_8_gram171_checked : box12133_8_gram171.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram169_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram171_run (by decide +kernel)

def box12133_8_gram169 : Tree 12 := .split 18 0x324042a5ba8551a454b8b5a1ba85b5a14251ba85b5a154a151a9ba85ba81a941a841a041 1 8 (128118433368351) box12133_8_gram170 box12133_8_gram171
private theorem box12133_8_gram169_checked : box12133_8_gram169.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram165_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram169_run box12133_8_gram169_left_eq box12133_8_gram169_right_eq box12133_8_gram170_checked box12133_8_gram171_checked

def box12133_8_gram165 : Tree 12 := .split 10 0x51a454b8b58051b8b498b198b098918490844081 1 10 (80006588117722) box12133_8_gram166 box12133_8_gram169
private theorem box12133_8_gram165_checked : box12133_8_gram165.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram164_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram165_run box12133_8_gram165_left_eq box12133_8_gram165_right_eq box12133_8_gram166_checked box12133_8_gram169_checked

private def box12133_8_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram164_right.bind (run row12133Orientation.signs 29 0x841080b990b840b880b440b3b062b2a1a251ba8551a460b3ba41b58054b8b384b184b0845183b580b4985398b09893849084ba8143814081a841))).map Grid.toRows)
private def box12133_8_gram172_run0 : Option (Grid 12) := box12133_8_gram172_run0Rows.map Grid.ofRows
private theorem box12133_8_gram172_run0_eq : (box12133_8_gram164_right.bind (run row12133Orientation.signs 29 0x841080b990b840b880b440b3b062b2a1a251ba8551a460b3ba41b58054b8b384b184b0845183b580b4985398b09893849084ba8143814081a841)) = box12133_8_gram172_run0 := by decide +kernel

private theorem box12133_8_gram172_run : box12133_8_gram164_right.bind (run row12133Orientation.signs 29 0x841080b990b840b880b440b3b062b2a1a251ba8551a460b3ba41b58054b8b384b184b0845183b580b4985398b09893849084ba8143814081a841) = box12133_8_gram172_run0 :=
  box12133_8_gram172_run0_eq

def box12133_8_gram172 : Tree 12 := .close 29 0x841080b990b840b880b440b3b062b2a1a251ba8551a460b3ba41b58054b8b384b184b0845183b580b4985398b09893849084ba8143814081a841
private theorem box12133_8_gram172_checked : box12133_8_gram172.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram164_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram172_run (by decide +kernel)

def box12133_8_gram164 : Tree 12 := .split 8 0x509890819031b1989384938143818031 4 8 (41458831926301) box12133_8_gram165 box12133_8_gram172
private theorem box12133_8_gram164_checked : box12133_8_gram164.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram163_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram164_run box12133_8_gram164_left_eq box12133_8_gram164_right_eq box12133_8_gram165_checked box12133_8_gram172_checked

private def box12133_8_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram163_right.bind (run row12133Orientation.signs 9 0xb580b0319031b19893849184938143818031))).map Grid.toRows)
private def box12133_8_gram173_run0 : Option (Grid 12) := box12133_8_gram173_run0Rows.map Grid.ofRows
private theorem box12133_8_gram173_run0_eq : (box12133_8_gram163_right.bind (run row12133Orientation.signs 9 0xb580b0319031b19893849184938143818031)) = box12133_8_gram173_run0 := by decide +kernel

private theorem box12133_8_gram173_run : box12133_8_gram163_right.bind (run row12133Orientation.signs 9 0xb580b0319031b19893849184938143818031) = box12133_8_gram173_run0 :=
  box12133_8_gram173_run0_eq

private def box12133_8_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram173_run0 0 0 4 8 (41458831926301) false).map Grid.toRows)
private def box12133_8_gram173_left : Option (Grid 12) := box12133_8_gram173_leftRows.map Grid.ofRows
private theorem box12133_8_gram173_left_eq : splitChild? row12133Orientation.signs box12133_8_gram173_run0 0 0 4 8 (41458831926301) false = box12133_8_gram173_left := by decide +kernel

private def box12133_8_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram173_run0 0 0 4 8 (41458831926301) true).map Grid.toRows)
private def box12133_8_gram173_right : Option (Grid 12) := box12133_8_gram173_rightRows.map Grid.ofRows
private theorem box12133_8_gram173_right_eq : splitChild? row12133Orientation.signs box12133_8_gram173_run0 0 0 4 8 (41458831926301) true = box12133_8_gram173_right := by decide +kernel

private def box12133_8_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram173_left.bind (run row12133Orientation.signs 32 0x10b3b052b2a1a25150a9a095ba85b58454a1b581a05151a954b8509851a451839031b58050a954b8b3985398b4819381ba41a941a041b03190314031b580b498b398b198b098938491849084ba814081a841))).map Grid.toRows)
private def box12133_8_gram174_run0 : Option (Grid 12) := box12133_8_gram174_run0Rows.map Grid.ofRows
private theorem box12133_8_gram174_run0_eq : (box12133_8_gram173_left.bind (run row12133Orientation.signs 32 0x10b3b052b2a1a25150a9a095ba85b58454a1b581a05151a954b8509851a451839031b58050a954b8b3985398b4819381ba41a941a041b03190314031b580b498b398b198b098938491849084ba814081a841)) = box12133_8_gram174_run0 := by decide +kernel

private def box12133_8_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram174_run0.bind (run row12133Orientation.signs 9 0x10b3b052b2a1a25150a9a095ba85b58454a1))).map Grid.toRows)
private def box12133_8_gram174_run32 : Option (Grid 12) := box12133_8_gram174_run32Rows.map Grid.ofRows
private theorem box12133_8_gram174_run32_eq : (box12133_8_gram174_run0.bind (run row12133Orientation.signs 9 0x10b3b052b2a1a25150a9a095ba85b58454a1)) = box12133_8_gram174_run32 := by decide +kernel

private theorem box12133_8_gram174_run : box12133_8_gram173_left.bind (run row12133Orientation.signs 41 0x10b3b052b2a1a25150a9a095ba85b58454a1b581a05151a954b8509851a451839031b58050a954b8b3985398b4819381ba41a941a041b03190314031b580b498b398b198b098938491849084ba814081a841) = box12133_8_gram174_run32 :=
  run_from_eq row12133Orientation.signs 32 9 0x10b3b052b2a1a25150a9a095ba85b58454a1b581a05151a954b8509851a451839031b58050a954b8b3985398b4819381ba41a941a041b03190314031b580b498b398b198b098938491849084ba814081a841 box12133_8_gram174_run0_eq (box12133_8_gram174_run32_eq)

def box12133_8_gram174 : Tree 12 := .close 41 0x10b3b052b2a1a25150a9a095ba85b58454a1b581a05151a954b8509851a451839031b58050a954b8b3985398b4819381ba41a941a041b03190314031b580b498b398b198b098938491849084ba814081a841
private theorem box12133_8_gram174_checked : box12133_8_gram174.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram173_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram174_run (by decide +kernel)

private def box12133_8_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram173_right.bind (run row12133Orientation.signs 12 0x108551a454b8b5a1ba8551a45183ba4154b8b498ba81a841))).map Grid.toRows)
private def box12133_8_gram175_run0 : Option (Grid 12) := box12133_8_gram175_run0Rows.map Grid.ofRows
private theorem box12133_8_gram175_run0_eq : (box12133_8_gram173_right.bind (run row12133Orientation.signs 12 0x108551a454b8b5a1ba8551a45183ba4154b8b498ba81a841)) = box12133_8_gram175_run0 := by decide +kernel

private theorem box12133_8_gram175_run : box12133_8_gram173_right.bind (run row12133Orientation.signs 12 0x108551a454b8b5a1ba8551a45183ba4154b8b498ba81a841) = box12133_8_gram175_run0 :=
  box12133_8_gram175_run0_eq

def box12133_8_gram175 : Tree 12 := .close 12 0x108551a454b8b5a1ba8551a45183ba4154b8b498ba81a841
private theorem box12133_8_gram175_checked : box12133_8_gram175.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram173_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram175_run (by decide +kernel)

def box12133_8_gram173 : Tree 12 := .split 9 0xb580b0319031b19893849184938143818031 4 8 (41458831926301) box12133_8_gram174 box12133_8_gram175
private theorem box12133_8_gram173_checked : box12133_8_gram173.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram163_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram173_run box12133_8_gram173_left_eq box12133_8_gram173_right_eq box12133_8_gram174_checked box12133_8_gram175_checked

def box12133_8_gram163 : Tree 12 := .split 0 0x0 1 8 (139403343787288) box12133_8_gram164 box12133_8_gram173
private theorem box12133_8_gram163_checked : box12133_8_gram163.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram162_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram163_run box12133_8_gram163_left_eq box12133_8_gram163_right_eq box12133_8_gram164_checked box12133_8_gram173_checked

private theorem box12133_8_gram176_run : box12133_8_gram162_right.bind (run row12133Orientation.signs 0 0x0) = box12133_8_gram162_right :=
  run_from_zero row12133Orientation.signs 0 box12133_8_gram162_right

private def box12133_8_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram162_right 0 0 1 8 (139403343787288) false).map Grid.toRows)
private def box12133_8_gram176_left : Option (Grid 12) := box12133_8_gram176_leftRows.map Grid.ofRows
private theorem box12133_8_gram176_left_eq : splitChild? row12133Orientation.signs box12133_8_gram162_right 0 0 1 8 (139403343787288) false = box12133_8_gram176_left := by decide +kernel

private def box12133_8_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram162_right 0 0 1 8 (139403343787288) true).map Grid.toRows)
private def box12133_8_gram176_right : Option (Grid 12) := box12133_8_gram176_rightRows.map Grid.ofRows
private theorem box12133_8_gram176_right_eq : splitChild? row12133Orientation.signs box12133_8_gram162_right 0 0 1 8 (139403343787288) true = box12133_8_gram176_right := by decide +kernel

private def box12133_8_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram176_left.bind (run row12133Orientation.signs 12 0xb580b098509890819031b198938490849381438140818031))).map Grid.toRows)
private def box12133_8_gram177_run0 : Option (Grid 12) := box12133_8_gram177_run0Rows.map Grid.ofRows
private theorem box12133_8_gram177_run0_eq : (box12133_8_gram176_left.bind (run row12133Orientation.signs 12 0xb580b098509890819031b198938490849381438140818031)) = box12133_8_gram177_run0 := by decide +kernel

private theorem box12133_8_gram177_run : box12133_8_gram176_left.bind (run row12133Orientation.signs 12 0xb580b098509890819031b198938490849381438140818031) = box12133_8_gram177_run0 :=
  box12133_8_gram177_run0_eq

private def box12133_8_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram177_run0 0 0 4 8 (41458831926301) false).map Grid.toRows)
private def box12133_8_gram177_left : Option (Grid 12) := box12133_8_gram177_leftRows.map Grid.ofRows
private theorem box12133_8_gram177_left_eq : splitChild? row12133Orientation.signs box12133_8_gram177_run0 0 0 4 8 (41458831926301) false = box12133_8_gram177_left := by decide +kernel

private def box12133_8_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram177_run0 0 0 4 8 (41458831926301) true).map Grid.toRows)
private def box12133_8_gram177_right : Option (Grid 12) := box12133_8_gram177_rightRows.map Grid.ofRows
private theorem box12133_8_gram177_right_eq : splitChild? row12133Orientation.signs box12133_8_gram177_run0 0 0 4 8 (41458831926301) true = box12133_8_gram177_right := by decide +kernel

private def box12133_8_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram177_left.bind (run row12133Orientation.signs 32 0xb398b198b098b052b5a1b2a193819081ba4181b0b1809180b130931090b8b0985098b052b2a15081a251213095b890b8ba8551a4b584b05254a1b2a1b581324054b842a5ba8551a4b58154b851a4b58154b851a4b58154b851a4b581a251425154b851a4b58050a954b8508454a1b58151a951a454b8ba81a941a041b58051b8b498b398b198b0989384918490844081a841))).map Grid.toRows)
private def box12133_8_gram178_run0 : Option (Grid 12) := box12133_8_gram178_run0Rows.map Grid.ofRows
private theorem box12133_8_gram178_run0_eq : (box12133_8_gram177_left.bind (run row12133Orientation.signs 32 0xb398b198b098b052b5a1b2a193819081ba4181b0b1809180b130931090b8b0985098b052b2a15081a251213095b890b8ba8551a4b584b05254a1b2a1b581324054b842a5ba8551a4b58154b851a4b58154b851a4b58154b851a4b581a251425154b851a4b58050a954b8508454a1b58151a951a454b8ba81a941a041b58051b8b498b398b198b0989384918490844081a841)) = box12133_8_gram178_run0 := by decide +kernel

private def box12133_8_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram178_run0.bind (run row12133Orientation.signs 32 0xb398b198b098b052b5a1b2a193819081ba4181b0b1809180b130931090b8b0985098b052b2a15081a251213095b890b8ba8551a4b584b05254a1b2a1b581324054b842a5ba8551a4b58154b851a4b58154b8))).map Grid.toRows)
private def box12133_8_gram178_run32 : Option (Grid 12) := box12133_8_gram178_run32Rows.map Grid.ofRows
private theorem box12133_8_gram178_run32_eq : (box12133_8_gram178_run0.bind (run row12133Orientation.signs 32 0xb398b198b098b052b5a1b2a193819081ba4181b0b1809180b130931090b8b0985098b052b2a15081a251213095b890b8ba8551a4b584b05254a1b2a1b581324054b842a5ba8551a4b58154b851a4b58154b8)) = box12133_8_gram178_run32 := by decide +kernel

private def box12133_8_gram178_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram178_run32.bind (run row12133Orientation.signs 9 0xb398b198b098b052b5a1b2a193819081ba41))).map Grid.toRows)
private def box12133_8_gram178_run64 : Option (Grid 12) := box12133_8_gram178_run64Rows.map Grid.ofRows
private theorem box12133_8_gram178_run64_eq : (box12133_8_gram178_run32.bind (run row12133Orientation.signs 9 0xb398b198b098b052b5a1b2a193819081ba41)) = box12133_8_gram178_run64 := by decide +kernel

private theorem box12133_8_gram178_run : box12133_8_gram177_left.bind (run row12133Orientation.signs 73 0xb398b198b098b052b5a1b2a193819081ba4181b0b1809180b130931090b8b0985098b052b2a15081a251213095b890b8ba8551a4b584b05254a1b2a1b581324054b842a5ba8551a4b58154b851a4b58154b851a4b58154b851a4b581a251425154b851a4b58050a954b8508454a1b58151a951a454b8ba81a941a041b58051b8b498b398b198b0989384918490844081a841) = box12133_8_gram178_run64 :=
  run_from_eq row12133Orientation.signs 32 41 0xb398b198b098b052b5a1b2a193819081ba4181b0b1809180b130931090b8b0985098b052b2a15081a251213095b890b8ba8551a4b584b05254a1b2a1b581324054b842a5ba8551a4b58154b851a4b58154b851a4b58154b851a4b581a251425154b851a4b58050a954b8508454a1b58151a951a454b8ba81a941a041b58051b8b498b398b198b0989384918490844081a841 box12133_8_gram178_run0_eq (run_from_eq row12133Orientation.signs 32 9 0xb398b198b098b052b5a1b2a193819081ba4181b0b1809180b130931090b8b0985098b052b2a15081a251213095b890b8ba8551a4b584b05254a1b2a1b581324054b842a5ba8551a4b58154b851a4b58154b8 box12133_8_gram178_run32_eq (box12133_8_gram178_run64_eq))

private def box12133_8_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram178_run64 0 0 1 10 (103116809605574) false).map Grid.toRows)
private def box12133_8_gram178_left : Option (Grid 12) := box12133_8_gram178_leftRows.map Grid.ofRows
private theorem box12133_8_gram178_left_eq : splitChild? row12133Orientation.signs box12133_8_gram178_run64 0 0 1 10 (103116809605574) false = box12133_8_gram178_left := by decide +kernel

private def box12133_8_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram178_run64 0 0 1 10 (103116809605574) true).map Grid.toRows)
private def box12133_8_gram178_right : Option (Grid 12) := box12133_8_gram178_rightRows.map Grid.ofRows
private theorem box12133_8_gram178_right_eq : splitChild? row12133Orientation.signs box12133_8_gram178_run64 0 0 1 10 (103116809605574) true = box12133_8_gram178_right := by decide +kernel

private def box12133_8_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram178_left.bind (run row12133Orientation.signs 2 0xb130b310))).map Grid.toRows)
private def box12133_8_gram179_run0 : Option (Grid 12) := box12133_8_gram179_run0Rows.map Grid.ofRows
private theorem box12133_8_gram179_run0_eq : (box12133_8_gram178_left.bind (run row12133Orientation.signs 2 0xb130b310)) = box12133_8_gram179_run0 := by decide +kernel

private theorem box12133_8_gram179_run : box12133_8_gram178_left.bind (run row12133Orientation.signs 2 0xb130b310) = box12133_8_gram179_run0 :=
  box12133_8_gram179_run0_eq

def box12133_8_gram179 : Tree 12 := .close 2 0xb130b310
private theorem box12133_8_gram179_checked : box12133_8_gram179.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram178_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram179_run (by decide +kernel)

private def box12133_8_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram178_right.bind (run row12133Orientation.signs 2 0xb130b310))).map Grid.toRows)
private def box12133_8_gram180_run0 : Option (Grid 12) := box12133_8_gram180_run0Rows.map Grid.ofRows
private theorem box12133_8_gram180_run0_eq : (box12133_8_gram178_right.bind (run row12133Orientation.signs 2 0xb130b310)) = box12133_8_gram180_run0 := by decide +kernel

private theorem box12133_8_gram180_run : box12133_8_gram178_right.bind (run row12133Orientation.signs 2 0xb130b310) = box12133_8_gram180_run0 :=
  box12133_8_gram180_run0_eq

def box12133_8_gram180 : Tree 12 := .close 2 0xb130b310
private theorem box12133_8_gram180_checked : box12133_8_gram180.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram178_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram180_run (by decide +kernel)

def box12133_8_gram178 : Tree 12 := .split 73 0xb398b198b098b052b5a1b2a193819081ba4181b0b1809180b130931090b8b0985098b052b2a15081a251213095b890b8ba8551a4b584b05254a1b2a1b581324054b842a5ba8551a4b58154b851a4b58154b851a4b58154b851a4b581a251425154b851a4b58050a954b8508454a1b58151a951a454b8ba81a941a041b58051b8b498b398b198b0989384918490844081a841 1 10 (103116809605574) box12133_8_gram179 box12133_8_gram180
private theorem box12133_8_gram178_checked : box12133_8_gram178.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram177_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram178_run box12133_8_gram178_left_eq box12133_8_gram178_right_eq box12133_8_gram179_checked box12133_8_gram180_checked

private def box12133_8_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram177_right.bind (run row12133Orientation.signs 25 0xa2b1a2512130321021baba8551a4b5a1b2a1a251ba4154b8ba8551a4b1845183b58054b8b4985398b09893849084ba81a841))).map Grid.toRows)
private def box12133_8_gram181_run0 : Option (Grid 12) := box12133_8_gram181_run0Rows.map Grid.ofRows
private theorem box12133_8_gram181_run0_eq : (box12133_8_gram177_right.bind (run row12133Orientation.signs 25 0xa2b1a2512130321021baba8551a4b5a1b2a1a251ba4154b8ba8551a4b1845183b58054b8b4985398b09893849084ba81a841)) = box12133_8_gram181_run0 := by decide +kernel

private theorem box12133_8_gram181_run : box12133_8_gram177_right.bind (run row12133Orientation.signs 25 0xa2b1a2512130321021baba8551a4b5a1b2a1a251ba4154b8ba8551a4b1845183b58054b8b4985398b09893849084ba81a841) = box12133_8_gram181_run0 :=
  box12133_8_gram181_run0_eq

def box12133_8_gram181 : Tree 12 := .close 25 0xa2b1a2512130321021baba8551a4b5a1b2a1a251ba4154b8ba8551a4b1845183b58054b8b4985398b09893849084ba81a841
private theorem box12133_8_gram181_checked : box12133_8_gram181.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram177_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram181_run (by decide +kernel)

def box12133_8_gram177 : Tree 12 := .split 12 0xb580b098509890819031b198938490849381438140818031 4 8 (41458831926301) box12133_8_gram178 box12133_8_gram181
private theorem box12133_8_gram177_checked : box12133_8_gram177.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram176_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram177_run box12133_8_gram177_left_eq box12133_8_gram177_right_eq box12133_8_gram178_checked box12133_8_gram181_checked

private def box12133_8_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram176_right.bind (run row12133Orientation.signs 9 0xb580b09890819031b1989384918443818031))).map Grid.toRows)
private def box12133_8_gram182_run0 : Option (Grid 12) := box12133_8_gram182_run0Rows.map Grid.ofRows
private theorem box12133_8_gram182_run0_eq : (box12133_8_gram176_right.bind (run row12133Orientation.signs 9 0xb580b09890819031b1989384918443818031)) = box12133_8_gram182_run0 := by decide +kernel

private theorem box12133_8_gram182_run : box12133_8_gram176_right.bind (run row12133Orientation.signs 9 0xb580b09890819031b1989384918443818031) = box12133_8_gram182_run0 :=
  box12133_8_gram182_run0_eq

private def box12133_8_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram182_run0 0 0 4 8 (41458831926301) false).map Grid.toRows)
private def box12133_8_gram182_left : Option (Grid 12) := box12133_8_gram182_leftRows.map Grid.ofRows
private theorem box12133_8_gram182_left_eq : splitChild? row12133Orientation.signs box12133_8_gram182_run0 0 0 4 8 (41458831926301) false = box12133_8_gram182_left := by decide +kernel

private def box12133_8_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram182_run0 0 0 4 8 (41458831926301) true).map Grid.toRows)
private def box12133_8_gram182_right : Option (Grid 12) := box12133_8_gram182_rightRows.map Grid.ofRows
private theorem box12133_8_gram182_right_eq : splitChild? row12133Orientation.signs box12133_8_gram182_run0 0 0 4 8 (41458831926301) true = box12133_8_gram182_right := by decide +kernel

private def box12133_8_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram182_left.bind (run row12133Orientation.signs 7 0x805151a951a4a94154b8b4989184))).map Grid.toRows)
private def box12133_8_gram183_run0 : Option (Grid 12) := box12133_8_gram183_run0Rows.map Grid.ofRows
private theorem box12133_8_gram183_run0_eq : (box12133_8_gram182_left.bind (run row12133Orientation.signs 7 0x805151a951a4a94154b8b4989184)) = box12133_8_gram183_run0 := by decide +kernel

private theorem box12133_8_gram183_run : box12133_8_gram182_left.bind (run row12133Orientation.signs 7 0x805151a951a4a94154b8b4989184) = box12133_8_gram183_run0 :=
  box12133_8_gram183_run0_eq

def box12133_8_gram183 : Tree 12 := .close 7 0x805151a951a4a94154b8b4989184
private theorem box12133_8_gram183_checked : box12133_8_gram183.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram182_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram183_run (by decide +kernel)

private def box12133_8_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram182_right.bind (run row12133Orientation.signs 25 0xb32121802130321021ba82b5b1a5ba85b584b5a154a1b2a1a251ba41ba8551a4b384b184518354b8b49853989384ba81a841))).map Grid.toRows)
private def box12133_8_gram184_run0 : Option (Grid 12) := box12133_8_gram184_run0Rows.map Grid.ofRows
private theorem box12133_8_gram184_run0_eq : (box12133_8_gram182_right.bind (run row12133Orientation.signs 25 0xb32121802130321021ba82b5b1a5ba85b584b5a154a1b2a1a251ba41ba8551a4b384b184518354b8b49853989384ba81a841)) = box12133_8_gram184_run0 := by decide +kernel

private theorem box12133_8_gram184_run : box12133_8_gram182_right.bind (run row12133Orientation.signs 25 0xb32121802130321021ba82b5b1a5ba85b584b5a154a1b2a1a251ba41ba8551a4b384b184518354b8b49853989384ba81a841) = box12133_8_gram184_run0 :=
  box12133_8_gram184_run0_eq

def box12133_8_gram184 : Tree 12 := .close 25 0xb32121802130321021ba82b5b1a5ba85b584b5a154a1b2a1a251ba41ba8551a4b384b184518354b8b49853989384ba81a841
private theorem box12133_8_gram184_checked : box12133_8_gram184.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram182_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram184_run (by decide +kernel)

def box12133_8_gram182 : Tree 12 := .split 9 0xb580b09890819031b1989384918443818031 4 8 (41458831926301) box12133_8_gram183 box12133_8_gram184
private theorem box12133_8_gram182_checked : box12133_8_gram182.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram176_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram182_run box12133_8_gram182_left_eq box12133_8_gram182_right_eq box12133_8_gram183_checked box12133_8_gram184_checked

def box12133_8_gram176 : Tree 12 := .split 0 0x0 1 8 (139403343787288) box12133_8_gram177 box12133_8_gram182
private theorem box12133_8_gram176_checked : box12133_8_gram176.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram162_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram176_run box12133_8_gram176_left_eq box12133_8_gram176_right_eq box12133_8_gram177_checked box12133_8_gram182_checked

def box12133_8_gram162 : Tree 12 := .split 1 0x9184 1 10 (91561698861648) box12133_8_gram163 box12133_8_gram176
private theorem box12133_8_gram162_checked : box12133_8_gram162.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram161_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram162_run box12133_8_gram162_left_eq box12133_8_gram162_right_eq box12133_8_gram163_checked box12133_8_gram176_checked

private def box12133_8_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram161_right.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_8_gram185_run0 : Option (Grid 12) := box12133_8_gram185_run0Rows.map Grid.ofRows
private theorem box12133_8_gram185_run0_eq : (box12133_8_gram161_right.bind (run row12133Orientation.signs 1 0xb498)) = box12133_8_gram185_run0 := by decide +kernel

private theorem box12133_8_gram185_run : box12133_8_gram161_right.bind (run row12133Orientation.signs 1 0xb498) = box12133_8_gram185_run0 :=
  box12133_8_gram185_run0_eq

private def box12133_8_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram185_run0 0 0 1 10 (91561698861648) false).map Grid.toRows)
private def box12133_8_gram185_left : Option (Grid 12) := box12133_8_gram185_leftRows.map Grid.ofRows
private theorem box12133_8_gram185_left_eq : splitChild? row12133Orientation.signs box12133_8_gram185_run0 0 0 1 10 (91561698861648) false = box12133_8_gram185_left := by decide +kernel

private def box12133_8_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram185_run0 0 0 1 10 (91561698861648) true).map Grid.toRows)
private def box12133_8_gram185_right : Option (Grid 12) := box12133_8_gram185_rightRows.map Grid.ofRows
private theorem box12133_8_gram185_right_eq : splitChild? row12133Orientation.signs box12133_8_gram185_run0 0 0 1 10 (91561698861648) true = box12133_8_gram185_right := by decide +kernel

private theorem box12133_8_gram186_run : box12133_8_gram185_left.bind (run row12133Orientation.signs 0 0x0) = box12133_8_gram185_left :=
  run_from_zero row12133Orientation.signs 0 box12133_8_gram185_left

private def box12133_8_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram185_left 0 0 1 8 (139403343787288) false).map Grid.toRows)
private def box12133_8_gram186_left : Option (Grid 12) := box12133_8_gram186_leftRows.map Grid.ofRows
private theorem box12133_8_gram186_left_eq : splitChild? row12133Orientation.signs box12133_8_gram185_left 0 0 1 8 (139403343787288) false = box12133_8_gram186_left := by decide +kernel

private def box12133_8_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram185_left 0 0 1 8 (139403343787288) true).map Grid.toRows)
private def box12133_8_gram186_right : Option (Grid 12) := box12133_8_gram186_rightRows.map Grid.ofRows
private theorem box12133_8_gram186_right_eq : splitChild? row12133Orientation.signs box12133_8_gram185_left 0 0 1 8 (139403343787288) true = box12133_8_gram186_right := by decide +kernel

private def box12133_8_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram186_left.bind (run row12133Orientation.signs 12 0x51839031b5805398ba8493849184b08443814081a8418031))).map Grid.toRows)
private def box12133_8_gram187_run0 : Option (Grid 12) := box12133_8_gram187_run0Rows.map Grid.ofRows
private theorem box12133_8_gram187_run0_eq : (box12133_8_gram186_left.bind (run row12133Orientation.signs 12 0x51839031b5805398ba8493849184b08443814081a8418031)) = box12133_8_gram187_run0 := by decide +kernel

private theorem box12133_8_gram187_run : box12133_8_gram186_left.bind (run row12133Orientation.signs 12 0x51839031b5805398ba8493849184b08443814081a8418031) = box12133_8_gram187_run0 :=
  box12133_8_gram187_run0_eq

private def box12133_8_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram187_run0 0 0 4 8 (79914426982719) false).map Grid.toRows)
private def box12133_8_gram187_left : Option (Grid 12) := box12133_8_gram187_leftRows.map Grid.ofRows
private theorem box12133_8_gram187_left_eq : splitChild? row12133Orientation.signs box12133_8_gram187_run0 0 0 4 8 (79914426982719) false = box12133_8_gram187_left := by decide +kernel

private def box12133_8_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram187_run0 0 0 4 8 (79914426982719) true).map Grid.toRows)
private def box12133_8_gram187_right : Option (Grid 12) := box12133_8_gram187_rightRows.map Grid.ofRows
private theorem box12133_8_gram187_right_eq : splitChild? row12133Orientation.signs box12133_8_gram187_run0 0 0 4 8 (79914426982719) true = box12133_8_gram187_right := by decide +kernel

private def box12133_8_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram187_left.bind (run row12133Orientation.signs 18 0xb062b2a1a251ba41ba8551a4b184b08460b3518354b8b4985398b1989384b0844381a841))).map Grid.toRows)
private def box12133_8_gram188_run0 : Option (Grid 12) := box12133_8_gram188_run0Rows.map Grid.ofRows
private theorem box12133_8_gram188_run0_eq : (box12133_8_gram187_left.bind (run row12133Orientation.signs 18 0xb062b2a1a251ba41ba8551a4b184b08460b3518354b8b4985398b1989384b0844381a841)) = box12133_8_gram188_run0 := by decide +kernel

private theorem box12133_8_gram188_run : box12133_8_gram187_left.bind (run row12133Orientation.signs 18 0xb062b2a1a251ba41ba8551a4b184b08460b3518354b8b4985398b1989384b0844381a841) = box12133_8_gram188_run0 :=
  box12133_8_gram188_run0_eq

def box12133_8_gram188 : Tree 12 := .close 18 0xb062b2a1a251ba41ba8551a4b184b08460b3518354b8b4985398b1989384b0844381a841
private theorem box12133_8_gram188_checked : box12133_8_gram188.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram187_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram188_run (by decide +kernel)

private def box12133_8_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram187_right.bind (run row12133Orientation.signs 18 0x312021b772b6b7a1b2a1a251ba41b7315180b498b19851985098ba85918490844081a841))).map Grid.toRows)
private def box12133_8_gram189_run0 : Option (Grid 12) := box12133_8_gram189_run0Rows.map Grid.ofRows
private theorem box12133_8_gram189_run0_eq : (box12133_8_gram187_right.bind (run row12133Orientation.signs 18 0x312021b772b6b7a1b2a1a251ba41b7315180b498b19851985098ba85918490844081a841)) = box12133_8_gram189_run0 := by decide +kernel

private theorem box12133_8_gram189_run : box12133_8_gram187_right.bind (run row12133Orientation.signs 18 0x312021b772b6b7a1b2a1a251ba41b7315180b498b19851985098ba85918490844081a841) = box12133_8_gram189_run0 :=
  box12133_8_gram189_run0_eq

def box12133_8_gram189 : Tree 12 := .close 18 0x312021b772b6b7a1b2a1a251ba41b7315180b498b19851985098ba85918490844081a841
private theorem box12133_8_gram189_checked : box12133_8_gram189.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram187_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram189_run (by decide +kernel)

def box12133_8_gram187 : Tree 12 := .split 12 0x51839031b5805398ba8493849184b08443814081a8418031 4 8 (79914426982719) box12133_8_gram188 box12133_8_gram189
private theorem box12133_8_gram187_checked : box12133_8_gram187.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram186_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram187_run box12133_8_gram187_left_eq box12133_8_gram187_right_eq box12133_8_gram188_checked box12133_8_gram189_checked

private def box12133_8_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram186_right.bind (run row12133Orientation.signs 11 0x51839083b5805398ba849384b08443814081a8418031))).map Grid.toRows)
private def box12133_8_gram190_run0 : Option (Grid 12) := box12133_8_gram190_run0Rows.map Grid.ofRows
private theorem box12133_8_gram190_run0_eq : (box12133_8_gram186_right.bind (run row12133Orientation.signs 11 0x51839083b5805398ba849384b08443814081a8418031)) = box12133_8_gram190_run0 := by decide +kernel

private theorem box12133_8_gram190_run : box12133_8_gram186_right.bind (run row12133Orientation.signs 11 0x51839083b5805398ba849384b08443814081a8418031) = box12133_8_gram190_run0 :=
  box12133_8_gram190_run0_eq

private def box12133_8_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram190_run0 0 0 4 8 (79914426982719) false).map Grid.toRows)
private def box12133_8_gram190_left : Option (Grid 12) := box12133_8_gram190_leftRows.map Grid.ofRows
private theorem box12133_8_gram190_left_eq : splitChild? row12133Orientation.signs box12133_8_gram190_run0 0 0 4 8 (79914426982719) false = box12133_8_gram190_left := by decide +kernel

private def box12133_8_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram190_run0 0 0 4 8 (79914426982719) true).map Grid.toRows)
private def box12133_8_gram190_right : Option (Grid 12) := box12133_8_gram190_rightRows.map Grid.ofRows
private theorem box12133_8_gram190_right_eq : splitChild? row12133Orientation.signs box12133_8_gram190_run0 0 0 4 8 (79914426982719) true = box12133_8_gram190_right := by decide +kernel

private def box12133_8_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram190_left.bind (run row12133Orientation.signs 32 0xb32121b02130b120321021b5b1a451a4b052b5a1b2a1a251ba4154b85098ba8551a4b384b184b0845183b5a19081ba4154b8b4985398b198ba85938491844381a841))).map Grid.toRows)
private def box12133_8_gram191_run0 : Option (Grid 12) := box12133_8_gram191_run0Rows.map Grid.ofRows
private theorem box12133_8_gram191_run0_eq : (box12133_8_gram190_left.bind (run row12133Orientation.signs 32 0xb32121b02130b120321021b5b1a451a4b052b5a1b2a1a251ba4154b85098ba8551a4b384b184b0845183b5a19081ba4154b8b4985398b198ba85938491844381a841)) = box12133_8_gram191_run0 := by decide +kernel

private def box12133_8_gram191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram191_run0.bind (run row12133Orientation.signs 1 0xb321))).map Grid.toRows)
private def box12133_8_gram191_run32 : Option (Grid 12) := box12133_8_gram191_run32Rows.map Grid.ofRows
private theorem box12133_8_gram191_run32_eq : (box12133_8_gram191_run0.bind (run row12133Orientation.signs 1 0xb321)) = box12133_8_gram191_run32 := by decide +kernel

private theorem box12133_8_gram191_run : box12133_8_gram190_left.bind (run row12133Orientation.signs 33 0xb32121b02130b120321021b5b1a451a4b052b5a1b2a1a251ba4154b85098ba8551a4b384b184b0845183b5a19081ba4154b8b4985398b198ba85938491844381a841) = box12133_8_gram191_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0xb32121b02130b120321021b5b1a451a4b052b5a1b2a1a251ba4154b85098ba8551a4b384b184b0845183b5a19081ba4154b8b4985398b198ba85938491844381a841 box12133_8_gram191_run0_eq (box12133_8_gram191_run32_eq)

def box12133_8_gram191 : Tree 12 := .close 33 0xb32121b02130b120321021b5b1a451a4b052b5a1b2a1a251ba4154b85098ba8551a4b384b184b0845183b5a19081ba4154b8b4985398b198ba85938491844381a841
private theorem box12133_8_gram191_checked : box12133_8_gram191.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram190_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram191_run (by decide +kernel)

private def box12133_8_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram190_right.bind (run row12133Orientation.signs 21 0x21a5a1b451a4a2b154b8b5985198ba85a8b4b1a4b5a1b2a1ba419580b498b1985098ba8591849084a841))).map Grid.toRows)
private def box12133_8_gram192_run0 : Option (Grid 12) := box12133_8_gram192_run0Rows.map Grid.ofRows
private theorem box12133_8_gram192_run0_eq : (box12133_8_gram190_right.bind (run row12133Orientation.signs 21 0x21a5a1b451a4a2b154b8b5985198ba85a8b4b1a4b5a1b2a1ba419580b498b1985098ba8591849084a841)) = box12133_8_gram192_run0 := by decide +kernel

private theorem box12133_8_gram192_run : box12133_8_gram190_right.bind (run row12133Orientation.signs 21 0x21a5a1b451a4a2b154b8b5985198ba85a8b4b1a4b5a1b2a1ba419580b498b1985098ba8591849084a841) = box12133_8_gram192_run0 :=
  box12133_8_gram192_run0_eq

def box12133_8_gram192 : Tree 12 := .close 21 0x21a5a1b451a4a2b154b8b5985198ba85a8b4b1a4b5a1b2a1ba419580b498b1985098ba8591849084a841
private theorem box12133_8_gram192_checked : box12133_8_gram192.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram190_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram192_run (by decide +kernel)

def box12133_8_gram190 : Tree 12 := .split 11 0x51839083b5805398ba849384b08443814081a8418031 4 8 (79914426982719) box12133_8_gram191 box12133_8_gram192
private theorem box12133_8_gram190_checked : box12133_8_gram190.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram186_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram190_run box12133_8_gram190_left_eq box12133_8_gram190_right_eq box12133_8_gram191_checked box12133_8_gram192_checked

def box12133_8_gram186 : Tree 12 := .split 0 0x0 1 8 (139403343787288) box12133_8_gram187 box12133_8_gram190
private theorem box12133_8_gram186_checked : box12133_8_gram186.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram185_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram186_run box12133_8_gram186_left_eq box12133_8_gram186_right_eq box12133_8_gram187_checked box12133_8_gram190_checked

private theorem box12133_8_gram193_run : box12133_8_gram185_right.bind (run row12133Orientation.signs 0 0x0) = box12133_8_gram185_right :=
  run_from_zero row12133Orientation.signs 0 box12133_8_gram185_right

private def box12133_8_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram185_right 0 0 1 8 (139403343787288) false).map Grid.toRows)
private def box12133_8_gram193_left : Option (Grid 12) := box12133_8_gram193_leftRows.map Grid.ofRows
private theorem box12133_8_gram193_left_eq : splitChild? row12133Orientation.signs box12133_8_gram185_right 0 0 1 8 (139403343787288) false = box12133_8_gram193_left := by decide +kernel

private def box12133_8_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram185_right 0 0 1 8 (139403343787288) true).map Grid.toRows)
private def box12133_8_gram193_right : Option (Grid 12) := box12133_8_gram193_rightRows.map Grid.ofRows
private theorem box12133_8_gram193_right_eq : splitChild? row12133Orientation.signs box12133_8_gram185_right 0 0 1 8 (139403343787288) true = box12133_8_gram193_right := by decide +kernel

private def box12133_8_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram193_left.bind (run row12133Orientation.signs 32 0xb120b21021baba85b052b2a1b581a251ba41b1989185b1a451a454b8b598ba85b5a1ba41b1a451a4958054b85098ba859084b580b198519890b4ba849184b0844081a8418031))).map Grid.toRows)
private def box12133_8_gram194_run0 : Option (Grid 12) := box12133_8_gram194_run0Rows.map Grid.ofRows
private theorem box12133_8_gram194_run0_eq : (box12133_8_gram193_left.bind (run row12133Orientation.signs 32 0xb120b21021baba85b052b2a1b581a251ba41b1989185b1a451a454b8b598ba85b5a1ba41b1a451a4958054b85098ba859084b580b198519890b4ba849184b0844081a8418031)) = box12133_8_gram194_run0 := by decide +kernel

private def box12133_8_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram194_run0.bind (run row12133Orientation.signs 3 0xb120b21021ba))).map Grid.toRows)
private def box12133_8_gram194_run32 : Option (Grid 12) := box12133_8_gram194_run32Rows.map Grid.ofRows
private theorem box12133_8_gram194_run32_eq : (box12133_8_gram194_run0.bind (run row12133Orientation.signs 3 0xb120b21021ba)) = box12133_8_gram194_run32 := by decide +kernel

private theorem box12133_8_gram194_run : box12133_8_gram193_left.bind (run row12133Orientation.signs 35 0xb120b21021baba85b052b2a1b581a251ba41b1989185b1a451a454b8b598ba85b5a1ba41b1a451a4958054b85098ba859084b580b198519890b4ba849184b0844081a8418031) = box12133_8_gram194_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0xb120b21021baba85b052b2a1b581a251ba41b1989185b1a451a454b8b598ba85b5a1ba41b1a451a4958054b85098ba859084b580b198519890b4ba849184b0844081a8418031 box12133_8_gram194_run0_eq (box12133_8_gram194_run32_eq)

def box12133_8_gram194 : Tree 12 := .close 35 0xb120b21021baba85b052b2a1b581a251ba41b1989185b1a451a454b8b598ba85b5a1ba41b1a451a4958054b85098ba859084b580b198519890b4ba849184b0844081a8418031
private theorem box12133_8_gram194_checked : box12133_8_gram194.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram193_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram194_run (by decide +kernel)

private def box12133_8_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram193_right.bind (run row12133Orientation.signs 7 0xb580b198ba84b0844081a8418031))).map Grid.toRows)
private def box12133_8_gram195_run0 : Option (Grid 12) := box12133_8_gram195_run0Rows.map Grid.ofRows
private theorem box12133_8_gram195_run0_eq : (box12133_8_gram193_right.bind (run row12133Orientation.signs 7 0xb580b198ba84b0844081a8418031)) = box12133_8_gram195_run0 := by decide +kernel

private theorem box12133_8_gram195_run : box12133_8_gram193_right.bind (run row12133Orientation.signs 7 0xb580b198ba84b0844081a8418031) = box12133_8_gram195_run0 :=
  box12133_8_gram195_run0_eq

private def box12133_8_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram195_run0 0 0 4 8 (79914426982719) false).map Grid.toRows)
private def box12133_8_gram195_left : Option (Grid 12) := box12133_8_gram195_leftRows.map Grid.ofRows
private theorem box12133_8_gram195_left_eq : splitChild? row12133Orientation.signs box12133_8_gram195_run0 0 0 4 8 (79914426982719) false = box12133_8_gram195_left := by decide +kernel

private def box12133_8_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram195_run0 0 0 4 8 (79914426982719) true).map Grid.toRows)
private def box12133_8_gram195_right : Option (Grid 12) := box12133_8_gram195_rightRows.map Grid.ofRows
private theorem box12133_8_gram195_right_eq : splitChild? row12133Orientation.signs box12133_8_gram195_run0 0 0 4 8 (79914426982719) true = box12133_8_gram195_right := by decide +kernel

private def box12133_8_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram195_left.bind (run row12133Orientation.signs 17 0xb1a5a195a1b4b1a451a45183ba41a94154b8b4985398ba859384b18491844381a841))).map Grid.toRows)
private def box12133_8_gram196_run0 : Option (Grid 12) := box12133_8_gram196_run0Rows.map Grid.ofRows
private theorem box12133_8_gram196_run0_eq : (box12133_8_gram195_left.bind (run row12133Orientation.signs 17 0xb1a5a195a1b4b1a451a45183ba41a94154b8b4985398ba859384b18491844381a841)) = box12133_8_gram196_run0 := by decide +kernel

private theorem box12133_8_gram196_run : box12133_8_gram195_left.bind (run row12133Orientation.signs 17 0xb1a5a195a1b4b1a451a45183ba41a94154b8b4985398ba859384b18491844381a841) = box12133_8_gram196_run0 :=
  box12133_8_gram196_run0_eq

def box12133_8_gram196 : Tree 12 := .close 17 0xb1a5a195a1b4b1a451a45183ba41a94154b8b4985398ba859384b18491844381a841
private theorem box12133_8_gram196_checked : box12133_8_gram196.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram195_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram196_run (by decide +kernel)

private def box12133_8_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram195_right.bind (run row12133Orientation.signs 8 0x41b8b19881b4b1a4b498ba859184a841))).map Grid.toRows)
private def box12133_8_gram197_run0 : Option (Grid 12) := box12133_8_gram197_run0Rows.map Grid.ofRows
private theorem box12133_8_gram197_run0_eq : (box12133_8_gram195_right.bind (run row12133Orientation.signs 8 0x41b8b19881b4b1a4b498ba859184a841)) = box12133_8_gram197_run0 := by decide +kernel

private theorem box12133_8_gram197_run : box12133_8_gram195_right.bind (run row12133Orientation.signs 8 0x41b8b19881b4b1a4b498ba859184a841) = box12133_8_gram197_run0 :=
  box12133_8_gram197_run0_eq

def box12133_8_gram197 : Tree 12 := .close 8 0x41b8b19881b4b1a4b498ba859184a841
private theorem box12133_8_gram197_checked : box12133_8_gram197.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram195_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram197_run (by decide +kernel)

def box12133_8_gram195 : Tree 12 := .split 7 0xb580b198ba84b0844081a8418031 4 8 (79914426982719) box12133_8_gram196 box12133_8_gram197
private theorem box12133_8_gram195_checked : box12133_8_gram195.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram193_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram195_run box12133_8_gram195_left_eq box12133_8_gram195_right_eq box12133_8_gram196_checked box12133_8_gram197_checked

def box12133_8_gram193 : Tree 12 := .split 0 0x0 1 8 (139403343787288) box12133_8_gram194 box12133_8_gram195
private theorem box12133_8_gram193_checked : box12133_8_gram193.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram185_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram193_run box12133_8_gram193_left_eq box12133_8_gram193_right_eq box12133_8_gram194_checked box12133_8_gram195_checked

def box12133_8_gram185 : Tree 12 := .split 1 0xb498 1 10 (91561698861648) box12133_8_gram186 box12133_8_gram193
private theorem box12133_8_gram185_checked : box12133_8_gram185.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram161_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram185_run box12133_8_gram185_left_eq box12133_8_gram185_right_eq box12133_8_gram186_checked box12133_8_gram193_checked

def box12133_8_gram161 : Tree 12 := .split 0 0x0 4 8 (60686629454510) box12133_8_gram162 box12133_8_gram185
theorem box12133_8_gram161_checked : box12133_8_gram161.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram160_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram161_run box12133_8_gram161_left_eq box12133_8_gram161_right_eq box12133_8_gram162_checked box12133_8_gram185_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
