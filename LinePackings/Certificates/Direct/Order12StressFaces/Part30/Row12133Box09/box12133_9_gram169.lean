module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09.Bounds

/-! # Gram checks for row 12133 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_9_gram169_run : box12133_9_gram168_left.bind (run row12133Orientation.signs 0 0x0) = box12133_9_gram168_left :=
  run_from_zero row12133Orientation.signs 0 box12133_9_gram168_left

private def box12133_9_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram168_left 0 0 4 8 (61625195447456) false).map Grid.toRows)
private def box12133_9_gram169_left : Option (Grid 12) := box12133_9_gram169_leftRows.map Grid.ofRows
private theorem box12133_9_gram169_left_eq : splitChild? row12133Orientation.signs box12133_9_gram168_left 0 0 4 8 (61625195447456) false = box12133_9_gram169_left := by decide +kernel

private def box12133_9_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram168_left 0 0 4 8 (61625195447456) true).map Grid.toRows)
private def box12133_9_gram169_right : Option (Grid 12) := box12133_9_gram169_rightRows.map Grid.ofRows
private theorem box12133_9_gram169_right_eq : splitChild? row12133Orientation.signs box12133_9_gram168_left 0 0 4 8 (61625195447456) true = box12133_9_gram169_right := by decide +kernel

private def box12133_9_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram169_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_9_gram170_run0 : Option (Grid 12) := box12133_9_gram170_run0Rows.map Grid.ofRows
private theorem box12133_9_gram170_run0_eq : (box12133_9_gram169_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_9_gram170_run0 := by decide +kernel

private theorem box12133_9_gram170_run : box12133_9_gram169_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_9_gram170_run0 :=
  box12133_9_gram170_run0_eq

private def box12133_9_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram170_run0 0 0 1 10 (92379220116636) false).map Grid.toRows)
private def box12133_9_gram170_left : Option (Grid 12) := box12133_9_gram170_leftRows.map Grid.ofRows
private theorem box12133_9_gram170_left_eq : splitChild? row12133Orientation.signs box12133_9_gram170_run0 0 0 1 10 (92379220116636) false = box12133_9_gram170_left := by decide +kernel

private def box12133_9_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram170_run0 0 0 1 10 (92379220116636) true).map Grid.toRows)
private def box12133_9_gram170_right : Option (Grid 12) := box12133_9_gram170_rightRows.map Grid.ofRows
private theorem box12133_9_gram170_right_eq : splitChild? row12133Orientation.signs box12133_9_gram170_run0 0 0 1 10 (92379220116636) true = box12133_9_gram170_right := by decide +kernel

private theorem box12133_9_gram171_run : box12133_9_gram170_left.bind (run row12133Orientation.signs 0 0x0) = box12133_9_gram170_left :=
  run_from_zero row12133Orientation.signs 0 box12133_9_gram170_left

private def box12133_9_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram170_left 0 0 1 8 (140016987361936) false).map Grid.toRows)
private def box12133_9_gram171_left : Option (Grid 12) := box12133_9_gram171_leftRows.map Grid.ofRows
private theorem box12133_9_gram171_left_eq : splitChild? row12133Orientation.signs box12133_9_gram170_left 0 0 1 8 (140016987361936) false = box12133_9_gram171_left := by decide +kernel

private def box12133_9_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram170_left 0 0 1 8 (140016987361936) true).map Grid.toRows)
private def box12133_9_gram171_right : Option (Grid 12) := box12133_9_gram171_rightRows.map Grid.ofRows
private theorem box12133_9_gram171_right_eq : splitChild? row12133Orientation.signs box12133_9_gram170_left 0 0 1 8 (140016987361936) true = box12133_9_gram171_right := by decide +kernel

private def box12133_9_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram171_left.bind (run row12133Orientation.signs 10 0xb580b098509890819031b1989384938143818031))).map Grid.toRows)
private def box12133_9_gram172_run0 : Option (Grid 12) := box12133_9_gram172_run0Rows.map Grid.ofRows
private theorem box12133_9_gram172_run0_eq : (box12133_9_gram171_left.bind (run row12133Orientation.signs 10 0xb580b098509890819031b1989384938143818031)) = box12133_9_gram172_run0 := by decide +kernel

private theorem box12133_9_gram172_run : box12133_9_gram171_left.bind (run row12133Orientation.signs 10 0xb580b098509890819031b1989384938143818031) = box12133_9_gram172_run0 :=
  box12133_9_gram172_run0_eq

private def box12133_9_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram172_run0 0 0 4 8 (42471301154685) false).map Grid.toRows)
private def box12133_9_gram172_left : Option (Grid 12) := box12133_9_gram172_leftRows.map Grid.ofRows
private theorem box12133_9_gram172_left_eq : splitChild? row12133Orientation.signs box12133_9_gram172_run0 0 0 4 8 (42471301154685) false = box12133_9_gram172_left := by decide +kernel

private def box12133_9_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram172_run0 0 0 4 8 (42471301154685) true).map Grid.toRows)
private def box12133_9_gram172_right : Option (Grid 12) := box12133_9_gram172_rightRows.map Grid.ofRows
private theorem box12133_9_gram172_right_eq : splitChild? row12133Orientation.signs box12133_9_gram172_run0 0 0 4 8 (42471301154685) true = box12133_9_gram172_right := by decide +kernel

private def box12133_9_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram172_left.bind (run row12133Orientation.signs 10 0x51a454b8b58051b8b498b198b098918490844081))).map Grid.toRows)
private def box12133_9_gram173_run0 : Option (Grid 12) := box12133_9_gram173_run0Rows.map Grid.ofRows
private theorem box12133_9_gram173_run0_eq : (box12133_9_gram172_left.bind (run row12133Orientation.signs 10 0x51a454b8b58051b8b498b198b098918490844081)) = box12133_9_gram173_run0 := by decide +kernel

private theorem box12133_9_gram173_run : box12133_9_gram172_left.bind (run row12133Orientation.signs 10 0x51a454b8b58051b8b498b198b098918490844081) = box12133_9_gram173_run0 :=
  box12133_9_gram173_run0_eq

private def box12133_9_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram173_run0 0 0 1 10 (80868917907515) false).map Grid.toRows)
private def box12133_9_gram173_left : Option (Grid 12) := box12133_9_gram173_leftRows.map Grid.ofRows
private theorem box12133_9_gram173_left_eq : splitChild? row12133Orientation.signs box12133_9_gram173_run0 0 0 1 10 (80868917907515) false = box12133_9_gram173_left := by decide +kernel

private def box12133_9_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram173_run0 0 0 1 10 (80868917907515) true).map Grid.toRows)
private def box12133_9_gram173_right : Option (Grid 12) := box12133_9_gram173_rightRows.map Grid.ofRows
private theorem box12133_9_gram173_right_eq : splitChild? row12133Orientation.signs box12133_9_gram173_run0 0 0 1 10 (80868917907515) true = box12133_9_gram173_right := by decide +kernel

private def box12133_9_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram173_left.bind (run row12133Orientation.signs 2 0x51a9a941))).map Grid.toRows)
private def box12133_9_gram174_run0 : Option (Grid 12) := box12133_9_gram174_run0Rows.map Grid.ofRows
private theorem box12133_9_gram174_run0_eq : (box12133_9_gram173_left.bind (run row12133Orientation.signs 2 0x51a9a941)) = box12133_9_gram174_run0 := by decide +kernel

private theorem box12133_9_gram174_run : box12133_9_gram173_left.bind (run row12133Orientation.signs 2 0x51a9a941) = box12133_9_gram174_run0 :=
  box12133_9_gram174_run0_eq

private def box12133_9_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram174_run0 0 0 1 8 (128772778220952) false).map Grid.toRows)
private def box12133_9_gram174_left : Option (Grid 12) := box12133_9_gram174_leftRows.map Grid.ofRows
private theorem box12133_9_gram174_left_eq : splitChild? row12133Orientation.signs box12133_9_gram174_run0 0 0 1 8 (128772778220952) false = box12133_9_gram174_left := by decide +kernel

private def box12133_9_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram174_run0 0 0 1 8 (128772778220952) true).map Grid.toRows)
private def box12133_9_gram174_right : Option (Grid 12) := box12133_9_gram174_rightRows.map Grid.ofRows
private theorem box12133_9_gram174_right_eq : splitChild? row12133Orientation.signs box12133_9_gram174_run0 0 0 1 8 (128772778220952) true = box12133_9_gram174_right := by decide +kernel

private def box12133_9_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram174_left.bind (run row12133Orientation.signs 21 0xb052b5a1b2a1a2512130321021ba50a9ba85b5a1ba81a251a04151b8b198b098ba8590814081a8418031))).map Grid.toRows)
private def box12133_9_gram175_run0 : Option (Grid 12) := box12133_9_gram175_run0Rows.map Grid.ofRows
private theorem box12133_9_gram175_run0_eq : (box12133_9_gram174_left.bind (run row12133Orientation.signs 21 0xb052b5a1b2a1a2512130321021ba50a9ba85b5a1ba81a251a04151b8b198b098ba8590814081a8418031)) = box12133_9_gram175_run0 := by decide +kernel

private theorem box12133_9_gram175_run : box12133_9_gram174_left.bind (run row12133Orientation.signs 21 0xb052b5a1b2a1a2512130321021ba50a9ba85b5a1ba81a251a04151b8b198b098ba8590814081a8418031) = box12133_9_gram175_run0 :=
  box12133_9_gram175_run0_eq

def box12133_9_gram175 : Tree 12 := .close 21 0xb052b5a1b2a1a2512130321021ba50a9ba85b5a1ba81a251a04151b8b198b098ba8590814081a8418031
private theorem box12133_9_gram175_checked : box12133_9_gram175.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram174_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram175_run (by decide +kernel)

private def box12133_9_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram174_right.bind (run row12133Orientation.signs 18 0xb052b5a1b2a150a1ba81a251a04151b8b198b0985098ba859184b58190814081a8418031))).map Grid.toRows)
private def box12133_9_gram176_run0 : Option (Grid 12) := box12133_9_gram176_run0Rows.map Grid.ofRows
private theorem box12133_9_gram176_run0_eq : (box12133_9_gram174_right.bind (run row12133Orientation.signs 18 0xb052b5a1b2a150a1ba81a251a04151b8b198b0985098ba859184b58190814081a8418031)) = box12133_9_gram176_run0 := by decide +kernel

private theorem box12133_9_gram176_run : box12133_9_gram174_right.bind (run row12133Orientation.signs 18 0xb052b5a1b2a150a1ba81a251a04151b8b198b0985098ba859184b58190814081a8418031) = box12133_9_gram176_run0 :=
  box12133_9_gram176_run0_eq

def box12133_9_gram176 : Tree 12 := .close 18 0xb052b5a1b2a150a1ba81a251a04151b8b198b0985098ba859184b58190814081a8418031
private theorem box12133_9_gram176_checked : box12133_9_gram176.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram174_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram176_run (by decide +kernel)

def box12133_9_gram174 : Tree 12 := .split 2 0x51a9a941 1 8 (128772778220952) box12133_9_gram175 box12133_9_gram176
private theorem box12133_9_gram174_checked : box12133_9_gram174.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram173_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram174_run box12133_9_gram174_left_eq box12133_9_gram174_right_eq box12133_9_gram175_checked box12133_9_gram176_checked

private def box12133_9_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram173_right.bind (run row12133Orientation.signs 21 0x51a4324042a554b8b5a1ba85b5a1ba85b5a1ba85b5a14251ba85b5a154a151a9ba85ba81a941a841a041))).map Grid.toRows)
private def box12133_9_gram177_run0 : Option (Grid 12) := box12133_9_gram177_run0Rows.map Grid.ofRows
private theorem box12133_9_gram177_run0_eq : (box12133_9_gram173_right.bind (run row12133Orientation.signs 21 0x51a4324042a554b8b5a1ba85b5a1ba85b5a1ba85b5a14251ba85b5a154a151a9ba85ba81a941a841a041)) = box12133_9_gram177_run0 := by decide +kernel

private theorem box12133_9_gram177_run : box12133_9_gram173_right.bind (run row12133Orientation.signs 21 0x51a4324042a554b8b5a1ba85b5a1ba85b5a1ba85b5a14251ba85b5a154a151a9ba85ba81a941a841a041) = box12133_9_gram177_run0 :=
  box12133_9_gram177_run0_eq

private def box12133_9_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram177_run0 0 0 1 8 (128772778220952) false).map Grid.toRows)
private def box12133_9_gram177_left : Option (Grid 12) := box12133_9_gram177_leftRows.map Grid.ofRows
private theorem box12133_9_gram177_left_eq : splitChild? row12133Orientation.signs box12133_9_gram177_run0 0 0 1 8 (128772778220952) false = box12133_9_gram177_left := by decide +kernel

private def box12133_9_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram177_run0 0 0 1 8 (128772778220952) true).map Grid.toRows)
private def box12133_9_gram177_right : Option (Grid 12) := box12133_9_gram177_rightRows.map Grid.ofRows
private theorem box12133_9_gram177_right_eq : splitChild? row12133Orientation.signs box12133_9_gram177_run0 0 0 1 8 (128772778220952) true = box12133_9_gram177_right := by decide +kernel

private def box12133_9_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram177_left.bind (run row12133Orientation.signs 17 0xb052b5a1b2a1ba81a25150a951b8b198b0985098ba859084a08190814081a8418031))).map Grid.toRows)
private def box12133_9_gram178_run0 : Option (Grid 12) := box12133_9_gram178_run0Rows.map Grid.ofRows
private theorem box12133_9_gram178_run0_eq : (box12133_9_gram177_left.bind (run row12133Orientation.signs 17 0xb052b5a1b2a1ba81a25150a951b8b198b0985098ba859084a08190814081a8418031)) = box12133_9_gram178_run0 := by decide +kernel

private theorem box12133_9_gram178_run : box12133_9_gram177_left.bind (run row12133Orientation.signs 17 0xb052b5a1b2a1ba81a25150a951b8b198b0985098ba859084a08190814081a8418031) = box12133_9_gram178_run0 :=
  box12133_9_gram178_run0_eq

def box12133_9_gram178 : Tree 12 := .close 17 0xb052b5a1b2a1ba81a25150a951b8b198b0985098ba859084a08190814081a8418031
private theorem box12133_9_gram178_checked : box12133_9_gram178.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram177_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram178_run (by decide +kernel)

private def box12133_9_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram177_right.bind (run row12133Orientation.signs 23 0x32b1b1802130321021bab398b198b098ba859384b052b5a1b2a150a1ba8193814381a0819081a251a84180312130))).map Grid.toRows)
private def box12133_9_gram179_run0 : Option (Grid 12) := box12133_9_gram179_run0Rows.map Grid.ofRows
private theorem box12133_9_gram179_run0_eq : (box12133_9_gram177_right.bind (run row12133Orientation.signs 23 0x32b1b1802130321021bab398b198b098ba859384b052b5a1b2a150a1ba8193814381a0819081a251a84180312130)) = box12133_9_gram179_run0 := by decide +kernel

private theorem box12133_9_gram179_run : box12133_9_gram177_right.bind (run row12133Orientation.signs 23 0x32b1b1802130321021bab398b198b098ba859384b052b5a1b2a150a1ba8193814381a0819081a251a84180312130) = box12133_9_gram179_run0 :=
  box12133_9_gram179_run0_eq

def box12133_9_gram179 : Tree 12 := .close 23 0x32b1b1802130321021bab398b198b098ba859384b052b5a1b2a150a1ba8193814381a0819081a251a84180312130
private theorem box12133_9_gram179_checked : box12133_9_gram179.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram177_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram179_run (by decide +kernel)

def box12133_9_gram177 : Tree 12 := .split 21 0x51a4324042a554b8b5a1ba85b5a1ba85b5a1ba85b5a14251ba85b5a154a151a9ba85ba81a941a841a041 1 8 (128772778220952) box12133_9_gram178 box12133_9_gram179
private theorem box12133_9_gram177_checked : box12133_9_gram177.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram173_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram177_run box12133_9_gram177_left_eq box12133_9_gram177_right_eq box12133_9_gram178_checked box12133_9_gram179_checked

def box12133_9_gram173 : Tree 12 := .split 10 0x51a454b8b58051b8b498b198b098918490844081 1 10 (80868917907515) box12133_9_gram174 box12133_9_gram177
private theorem box12133_9_gram173_checked : box12133_9_gram173.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram172_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram173_run box12133_9_gram173_left_eq box12133_9_gram173_right_eq box12133_9_gram174_checked box12133_9_gram177_checked

private def box12133_9_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram172_right.bind (run row12133Orientation.signs 32 0x402142b021b0b240b130213040b8b19842a581a5918551a4b062b2a1a251324054b842a5ba8551a460b3b5a154b851a4b384b184b0845183ba41b580421054b8b4985398b198b098ba85938491849084ba8143814081a841))).map Grid.toRows)
private def box12133_9_gram180_run0 : Option (Grid 12) := box12133_9_gram180_run0Rows.map Grid.ofRows
private theorem box12133_9_gram180_run0_eq : (box12133_9_gram172_right.bind (run row12133Orientation.signs 32 0x402142b021b0b240b130213040b8b19842a581a5918551a4b062b2a1a251324054b842a5ba8551a460b3b5a154b851a4b384b184b0845183ba41b580421054b8b4985398b198b098ba85938491849084ba8143814081a841)) = box12133_9_gram180_run0 := by decide +kernel

private def box12133_9_gram180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram180_run0.bind (run row12133Orientation.signs 12 0x402142b021b0b240b130213040b8b19842a581a5918551a4))).map Grid.toRows)
private def box12133_9_gram180_run32 : Option (Grid 12) := box12133_9_gram180_run32Rows.map Grid.ofRows
private theorem box12133_9_gram180_run32_eq : (box12133_9_gram180_run0.bind (run row12133Orientation.signs 12 0x402142b021b0b240b130213040b8b19842a581a5918551a4)) = box12133_9_gram180_run32 := by decide +kernel

private theorem box12133_9_gram180_run : box12133_9_gram172_right.bind (run row12133Orientation.signs 44 0x402142b021b0b240b130213040b8b19842a581a5918551a4b062b2a1a251324054b842a5ba8551a460b3b5a154b851a4b384b184b0845183ba41b580421054b8b4985398b198b098ba85938491849084ba8143814081a841) = box12133_9_gram180_run32 :=
  run_from_eq row12133Orientation.signs 32 12 0x402142b021b0b240b130213040b8b19842a581a5918551a4b062b2a1a251324054b842a5ba8551a460b3b5a154b851a4b384b184b0845183ba41b580421054b8b4985398b198b098ba85938491849084ba8143814081a841 box12133_9_gram180_run0_eq (box12133_9_gram180_run32_eq)

def box12133_9_gram180 : Tree 12 := .close 44 0x402142b021b0b240b130213040b8b19842a581a5918551a4b062b2a1a251324054b842a5ba8551a460b3b5a154b851a4b384b184b0845183ba41b580421054b8b4985398b198b098ba85938491849084ba8143814081a841
private theorem box12133_9_gram180_checked : box12133_9_gram180.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram172_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram180_run (by decide +kernel)

def box12133_9_gram172 : Tree 12 := .split 10 0xb580b098509890819031b1989384938143818031 4 8 (42471301154685) box12133_9_gram173 box12133_9_gram180
private theorem box12133_9_gram172_checked : box12133_9_gram172.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram171_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram172_run box12133_9_gram172_left_eq box12133_9_gram172_right_eq box12133_9_gram173_checked box12133_9_gram180_checked

private def box12133_9_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram171_right.bind (run row12133Orientation.signs 9 0xb580b0319031b19893849184938143818031))).map Grid.toRows)
private def box12133_9_gram181_run0 : Option (Grid 12) := box12133_9_gram181_run0Rows.map Grid.ofRows
private theorem box12133_9_gram181_run0_eq : (box12133_9_gram171_right.bind (run row12133Orientation.signs 9 0xb580b0319031b19893849184938143818031)) = box12133_9_gram181_run0 := by decide +kernel

private theorem box12133_9_gram181_run : box12133_9_gram171_right.bind (run row12133Orientation.signs 9 0xb580b0319031b19893849184938143818031) = box12133_9_gram181_run0 :=
  box12133_9_gram181_run0_eq

private def box12133_9_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram181_run0 0 0 4 8 (42471301154685) false).map Grid.toRows)
private def box12133_9_gram181_left : Option (Grid 12) := box12133_9_gram181_leftRows.map Grid.ofRows
private theorem box12133_9_gram181_left_eq : splitChild? row12133Orientation.signs box12133_9_gram181_run0 0 0 4 8 (42471301154685) false = box12133_9_gram181_left := by decide +kernel

private def box12133_9_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram181_run0 0 0 4 8 (42471301154685) true).map Grid.toRows)
private def box12133_9_gram181_right : Option (Grid 12) := box12133_9_gram181_rightRows.map Grid.ofRows
private theorem box12133_9_gram181_right_eq : splitChild? row12133Orientation.signs box12133_9_gram181_run0 0 0 4 8 (42471301154685) true = box12133_9_gram181_right := by decide +kernel

private def box12133_9_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram181_left.bind (run row12133Orientation.signs 32 0x10b3b052b2a150a9ba85b58454a1b581a2515183a095538454a1a051531051a954b8509851a451839031b58050a954b8b3985398b098b4819381a941a04190314031b580b198b09893849184908443814081a841))).map Grid.toRows)
private def box12133_9_gram182_run0 : Option (Grid 12) := box12133_9_gram182_run0Rows.map Grid.ofRows
private theorem box12133_9_gram182_run0_eq : (box12133_9_gram181_left.bind (run row12133Orientation.signs 32 0x10b3b052b2a150a9ba85b58454a1b581a2515183a095538454a1a051531051a954b8509851a451839031b58050a954b8b3985398b098b4819381a941a04190314031b580b198b09893849184908443814081a841)) = box12133_9_gram182_run0 := by decide +kernel

private def box12133_9_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram182_run0.bind (run row12133Orientation.signs 10 0x10b3b052b2a150a9ba85b58454a1b581a2515183))).map Grid.toRows)
private def box12133_9_gram182_run32 : Option (Grid 12) := box12133_9_gram182_run32Rows.map Grid.ofRows
private theorem box12133_9_gram182_run32_eq : (box12133_9_gram182_run0.bind (run row12133Orientation.signs 10 0x10b3b052b2a150a9ba85b58454a1b581a2515183)) = box12133_9_gram182_run32 := by decide +kernel

private theorem box12133_9_gram182_run : box12133_9_gram181_left.bind (run row12133Orientation.signs 42 0x10b3b052b2a150a9ba85b58454a1b581a2515183a095538454a1a051531051a954b8509851a451839031b58050a954b8b3985398b098b4819381a941a04190314031b580b198b09893849184908443814081a841) = box12133_9_gram182_run32 :=
  run_from_eq row12133Orientation.signs 32 10 0x10b3b052b2a150a9ba85b58454a1b581a2515183a095538454a1a051531051a954b8509851a451839031b58050a954b8b3985398b098b4819381a941a04190314031b580b198b09893849184908443814081a841 box12133_9_gram182_run0_eq (box12133_9_gram182_run32_eq)

def box12133_9_gram182 : Tree 12 := .close 42 0x10b3b052b2a150a9ba85b58454a1b581a2515183a095538454a1a051531051a954b8509851a451839031b58050a954b8b3985398b098b4819381a941a04190314031b580b198b09893849184908443814081a841
private theorem box12133_9_gram182_checked : box12133_9_gram182.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram181_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram182_run (by decide +kernel)

private def box12133_9_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram181_right.bind (run row12133Orientation.signs 12 0x108551a454b8b5a1ba8551a45183ba4154b8b498ba81a841))).map Grid.toRows)
private def box12133_9_gram183_run0 : Option (Grid 12) := box12133_9_gram183_run0Rows.map Grid.ofRows
private theorem box12133_9_gram183_run0_eq : (box12133_9_gram181_right.bind (run row12133Orientation.signs 12 0x108551a454b8b5a1ba8551a45183ba4154b8b498ba81a841)) = box12133_9_gram183_run0 := by decide +kernel

private theorem box12133_9_gram183_run : box12133_9_gram181_right.bind (run row12133Orientation.signs 12 0x108551a454b8b5a1ba8551a45183ba4154b8b498ba81a841) = box12133_9_gram183_run0 :=
  box12133_9_gram183_run0_eq

def box12133_9_gram183 : Tree 12 := .close 12 0x108551a454b8b5a1ba8551a45183ba4154b8b498ba81a841
private theorem box12133_9_gram183_checked : box12133_9_gram183.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram181_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram183_run (by decide +kernel)

def box12133_9_gram181 : Tree 12 := .split 9 0xb580b0319031b19893849184938143818031 4 8 (42471301154685) box12133_9_gram182 box12133_9_gram183
private theorem box12133_9_gram181_checked : box12133_9_gram181.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram171_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram181_run box12133_9_gram181_left_eq box12133_9_gram181_right_eq box12133_9_gram182_checked box12133_9_gram183_checked

def box12133_9_gram171 : Tree 12 := .split 0 0x0 1 8 (140016987361936) box12133_9_gram172 box12133_9_gram181
private theorem box12133_9_gram171_checked : box12133_9_gram171.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram170_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram171_run box12133_9_gram171_left_eq box12133_9_gram171_right_eq box12133_9_gram172_checked box12133_9_gram181_checked

private theorem box12133_9_gram184_run : box12133_9_gram170_right.bind (run row12133Orientation.signs 0 0x0) = box12133_9_gram170_right :=
  run_from_zero row12133Orientation.signs 0 box12133_9_gram170_right

private def box12133_9_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram170_right 0 0 1 8 (140016987361936) false).map Grid.toRows)
private def box12133_9_gram184_left : Option (Grid 12) := box12133_9_gram184_leftRows.map Grid.ofRows
private theorem box12133_9_gram184_left_eq : splitChild? row12133Orientation.signs box12133_9_gram170_right 0 0 1 8 (140016987361936) false = box12133_9_gram184_left := by decide +kernel

private def box12133_9_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram170_right 0 0 1 8 (140016987361936) true).map Grid.toRows)
private def box12133_9_gram184_right : Option (Grid 12) := box12133_9_gram184_rightRows.map Grid.ofRows
private theorem box12133_9_gram184_right_eq : splitChild? row12133Orientation.signs box12133_9_gram170_right 0 0 1 8 (140016987361936) true = box12133_9_gram184_right := by decide +kernel

private def box12133_9_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram184_left.bind (run row12133Orientation.signs 12 0xb580b098509890819031b198938490849381438140818031))).map Grid.toRows)
private def box12133_9_gram185_run0 : Option (Grid 12) := box12133_9_gram185_run0Rows.map Grid.ofRows
private theorem box12133_9_gram185_run0_eq : (box12133_9_gram184_left.bind (run row12133Orientation.signs 12 0xb580b098509890819031b198938490849381438140818031)) = box12133_9_gram185_run0 := by decide +kernel

private theorem box12133_9_gram185_run : box12133_9_gram184_left.bind (run row12133Orientation.signs 12 0xb580b098509890819031b198938490849381438140818031) = box12133_9_gram185_run0 :=
  box12133_9_gram185_run0_eq

private def box12133_9_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram185_run0 0 0 4 8 (42471301154685) false).map Grid.toRows)
private def box12133_9_gram185_left : Option (Grid 12) := box12133_9_gram185_leftRows.map Grid.ofRows
private theorem box12133_9_gram185_left_eq : splitChild? row12133Orientation.signs box12133_9_gram185_run0 0 0 4 8 (42471301154685) false = box12133_9_gram185_left := by decide +kernel

private def box12133_9_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram185_run0 0 0 4 8 (42471301154685) true).map Grid.toRows)
private def box12133_9_gram185_right : Option (Grid 12) := box12133_9_gram185_rightRows.map Grid.ofRows
private theorem box12133_9_gram185_right_eq : splitChild? row12133Orientation.signs box12133_9_gram185_run0 0 0 4 8 (42471301154685) true = box12133_9_gram185_right := by decide +kernel

private def box12133_9_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram185_left.bind (run row12133Orientation.signs 15 0xba85b58151a951a454b8a941b58051b8b498b198b098918490844081a841))).map Grid.toRows)
private def box12133_9_gram186_run0 : Option (Grid 12) := box12133_9_gram186_run0Rows.map Grid.ofRows
private theorem box12133_9_gram186_run0_eq : (box12133_9_gram185_left.bind (run row12133Orientation.signs 15 0xba85b58151a951a454b8a941b58051b8b498b198b098918490844081a841)) = box12133_9_gram186_run0 := by decide +kernel

private theorem box12133_9_gram186_run : box12133_9_gram185_left.bind (run row12133Orientation.signs 15 0xba85b58151a951a454b8a941b58051b8b498b198b098918490844081a841) = box12133_9_gram186_run0 :=
  box12133_9_gram186_run0_eq

private def box12133_9_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram186_run0 0 0 1 10 (103889522325756) false).map Grid.toRows)
private def box12133_9_gram186_left : Option (Grid 12) := box12133_9_gram186_leftRows.map Grid.ofRows
private theorem box12133_9_gram186_left_eq : splitChild? row12133Orientation.signs box12133_9_gram186_run0 0 0 1 10 (103889522325756) false = box12133_9_gram186_left := by decide +kernel

private def box12133_9_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram186_run0 0 0 1 10 (103889522325756) true).map Grid.toRows)
private def box12133_9_gram186_right : Option (Grid 12) := box12133_9_gram186_rightRows.map Grid.ofRows
private theorem box12133_9_gram186_right_eq : splitChild? row12133Orientation.signs box12133_9_gram186_run0 0 0 1 10 (103889522325756) true = box12133_9_gram186_right := by decide +kernel

private def box12133_9_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram186_left.bind (run row12133Orientation.signs 32 0xb09890a550b2b052b2a1a2512130321021ba50a9a095ba8551a4b58454a1b581a251a05154b851a45184b5a154a151a950a954b8ba85b5a1ba81a941a841a041))).map Grid.toRows)
private def box12133_9_gram187_run0 : Option (Grid 12) := box12133_9_gram187_run0Rows.map Grid.ofRows
private theorem box12133_9_gram187_run0_eq : (box12133_9_gram186_left.bind (run row12133Orientation.signs 32 0xb09890a550b2b052b2a1a2512130321021ba50a9a095ba8551a4b58454a1b581a251a05154b851a45184b5a154a151a950a954b8ba85b5a1ba81a941a841a041)) = box12133_9_gram187_run0 := by decide +kernel

private theorem box12133_9_gram187_run : box12133_9_gram186_left.bind (run row12133Orientation.signs 32 0xb09890a550b2b052b2a1a2512130321021ba50a9a095ba8551a4b58454a1b581a251a05154b851a45184b5a154a151a950a954b8ba85b5a1ba81a941a841a041) = box12133_9_gram187_run0 :=
  box12133_9_gram187_run0_eq

def box12133_9_gram187 : Tree 12 := .close 32 0xb09890a550b2b052b2a1a2512130321021ba50a9a095ba8551a4b58454a1b581a251a05154b851a45184b5a154a151a950a954b8ba85b5a1ba81a941a841a041
private theorem box12133_9_gram187_checked : box12133_9_gram187.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram186_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram187_run (by decide +kernel)

private def box12133_9_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram186_right.bind (run row12133Orientation.signs 6 0x108551a454b8b5a1ba81a841))).map Grid.toRows)
private def box12133_9_gram188_run0 : Option (Grid 12) := box12133_9_gram188_run0Rows.map Grid.ofRows
private theorem box12133_9_gram188_run0_eq : (box12133_9_gram186_right.bind (run row12133Orientation.signs 6 0x108551a454b8b5a1ba81a841)) = box12133_9_gram188_run0 := by decide +kernel

private theorem box12133_9_gram188_run : box12133_9_gram186_right.bind (run row12133Orientation.signs 6 0x108551a454b8b5a1ba81a841) = box12133_9_gram188_run0 :=
  box12133_9_gram188_run0_eq

def box12133_9_gram188 : Tree 12 := .close 6 0x108551a454b8b5a1ba81a841
private theorem box12133_9_gram188_checked : box12133_9_gram188.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram186_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram188_run (by decide +kernel)

def box12133_9_gram186 : Tree 12 := .split 15 0xba85b58151a951a454b8a941b58051b8b498b198b098918490844081a841 1 10 (103889522325756) box12133_9_gram187 box12133_9_gram188
private theorem box12133_9_gram186_checked : box12133_9_gram186.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram185_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram186_run box12133_9_gram186_left_eq box12133_9_gram186_right_eq box12133_9_gram187_checked box12133_9_gram188_checked

private def box12133_9_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram185_right.bind (run row12133Orientation.signs 32 0xa2b1a2512130321021bab198ba85918551a4b5a1b2a1a251ba41a84054b8ba8551a4b1845183a041b58054b8b4985398b09893849084ba814381a0814081a841))).map Grid.toRows)
private def box12133_9_gram189_run0 : Option (Grid 12) := box12133_9_gram189_run0Rows.map Grid.ofRows
private theorem box12133_9_gram189_run0_eq : (box12133_9_gram185_right.bind (run row12133Orientation.signs 32 0xa2b1a2512130321021bab198ba85918551a4b5a1b2a1a251ba41a84054b8ba8551a4b1845183a041b58054b8b4985398b09893849084ba814381a0814081a841)) = box12133_9_gram189_run0 := by decide +kernel

private theorem box12133_9_gram189_run : box12133_9_gram185_right.bind (run row12133Orientation.signs 32 0xa2b1a2512130321021bab198ba85918551a4b5a1b2a1a251ba41a84054b8ba8551a4b1845183a041b58054b8b4985398b09893849084ba814381a0814081a841) = box12133_9_gram189_run0 :=
  box12133_9_gram189_run0_eq

def box12133_9_gram189 : Tree 12 := .close 32 0xa2b1a2512130321021bab198ba85918551a4b5a1b2a1a251ba41a84054b8ba8551a4b1845183a041b58054b8b4985398b09893849084ba814381a0814081a841
private theorem box12133_9_gram189_checked : box12133_9_gram189.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram185_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram189_run (by decide +kernel)

def box12133_9_gram185 : Tree 12 := .split 12 0xb580b098509890819031b198938490849381438140818031 4 8 (42471301154685) box12133_9_gram186 box12133_9_gram189
private theorem box12133_9_gram185_checked : box12133_9_gram185.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram184_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram185_run box12133_9_gram185_left_eq box12133_9_gram185_right_eq box12133_9_gram186_checked box12133_9_gram189_checked

private def box12133_9_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram184_right.bind (run row12133Orientation.signs 9 0xb580b09890819031b1989384918443818031))).map Grid.toRows)
private def box12133_9_gram190_run0 : Option (Grid 12) := box12133_9_gram190_run0Rows.map Grid.ofRows
private theorem box12133_9_gram190_run0_eq : (box12133_9_gram184_right.bind (run row12133Orientation.signs 9 0xb580b09890819031b1989384918443818031)) = box12133_9_gram190_run0 := by decide +kernel

private theorem box12133_9_gram190_run : box12133_9_gram184_right.bind (run row12133Orientation.signs 9 0xb580b09890819031b1989384918443818031) = box12133_9_gram190_run0 :=
  box12133_9_gram190_run0_eq

private def box12133_9_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram190_run0 0 0 4 8 (42471301154685) false).map Grid.toRows)
private def box12133_9_gram190_left : Option (Grid 12) := box12133_9_gram190_leftRows.map Grid.ofRows
private theorem box12133_9_gram190_left_eq : splitChild? row12133Orientation.signs box12133_9_gram190_run0 0 0 4 8 (42471301154685) false = box12133_9_gram190_left := by decide +kernel

private def box12133_9_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram190_run0 0 0 4 8 (42471301154685) true).map Grid.toRows)
private def box12133_9_gram190_right : Option (Grid 12) := box12133_9_gram190_rightRows.map Grid.ofRows
private theorem box12133_9_gram190_right_eq : splitChild? row12133Orientation.signs box12133_9_gram190_run0 0 0 4 8 (42471301154685) true = box12133_9_gram190_right := by decide +kernel

private def box12133_9_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram190_left.bind (run row12133Orientation.signs 21 0xb052b2a1b5815081a251b03151a9b3985098ba8551a49381a94154b851b8b498b19893849184ba81a841))).map Grid.toRows)
private def box12133_9_gram191_run0 : Option (Grid 12) := box12133_9_gram191_run0Rows.map Grid.ofRows
private theorem box12133_9_gram191_run0_eq : (box12133_9_gram190_left.bind (run row12133Orientation.signs 21 0xb052b2a1b5815081a251b03151a9b3985098ba8551a49381a94154b851b8b498b19893849184ba81a841)) = box12133_9_gram191_run0 := by decide +kernel

private theorem box12133_9_gram191_run : box12133_9_gram190_left.bind (run row12133Orientation.signs 21 0xb052b2a1b5815081a251b03151a9b3985098ba8551a49381a94154b851b8b498b19893849184ba81a841) = box12133_9_gram191_run0 :=
  box12133_9_gram191_run0_eq

def box12133_9_gram191 : Tree 12 := .close 21 0xb052b2a1b5815081a251b03151a9b3985098ba8551a49381a94154b851b8b498b19893849184ba81a841
private theorem box12133_9_gram191_checked : box12133_9_gram191.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram190_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram191_run (by decide +kernel)

private def box12133_9_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram190_right.bind (run row12133Orientation.signs 32 0xb32121802130321021bab19882b5b1a5ba8551a4b5849154b5a154a1b2a1a251ba4154b8ba8551a4b384b1845183b58054b8b4985398b09893849084ba8143814081a841))).map Grid.toRows)
private def box12133_9_gram192_run0 : Option (Grid 12) := box12133_9_gram192_run0Rows.map Grid.ofRows
private theorem box12133_9_gram192_run0_eq : (box12133_9_gram190_right.bind (run row12133Orientation.signs 32 0xb32121802130321021bab19882b5b1a5ba8551a4b5849154b5a154a1b2a1a251ba4154b8ba8551a4b384b1845183b58054b8b4985398b09893849084ba8143814081a841)) = box12133_9_gram192_run0 := by decide +kernel

private def box12133_9_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram192_run0.bind (run row12133Orientation.signs 2 0xb3212180))).map Grid.toRows)
private def box12133_9_gram192_run32 : Option (Grid 12) := box12133_9_gram192_run32Rows.map Grid.ofRows
private theorem box12133_9_gram192_run32_eq : (box12133_9_gram192_run0.bind (run row12133Orientation.signs 2 0xb3212180)) = box12133_9_gram192_run32 := by decide +kernel

private theorem box12133_9_gram192_run : box12133_9_gram190_right.bind (run row12133Orientation.signs 34 0xb32121802130321021bab19882b5b1a5ba8551a4b5849154b5a154a1b2a1a251ba4154b8ba8551a4b384b1845183b58054b8b4985398b09893849084ba8143814081a841) = box12133_9_gram192_run32 :=
  run_from_eq row12133Orientation.signs 32 2 0xb32121802130321021bab19882b5b1a5ba8551a4b5849154b5a154a1b2a1a251ba4154b8ba8551a4b384b1845183b58054b8b4985398b09893849084ba8143814081a841 box12133_9_gram192_run0_eq (box12133_9_gram192_run32_eq)

def box12133_9_gram192 : Tree 12 := .close 34 0xb32121802130321021bab19882b5b1a5ba8551a4b5849154b5a154a1b2a1a251ba4154b8ba8551a4b384b1845183b58054b8b4985398b09893849084ba8143814081a841
private theorem box12133_9_gram192_checked : box12133_9_gram192.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram190_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram192_run (by decide +kernel)

def box12133_9_gram190 : Tree 12 := .split 9 0xb580b09890819031b1989384918443818031 4 8 (42471301154685) box12133_9_gram191 box12133_9_gram192
private theorem box12133_9_gram190_checked : box12133_9_gram190.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram184_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram190_run box12133_9_gram190_left_eq box12133_9_gram190_right_eq box12133_9_gram191_checked box12133_9_gram192_checked

def box12133_9_gram184 : Tree 12 := .split 0 0x0 1 8 (140016987361936) box12133_9_gram185 box12133_9_gram190
private theorem box12133_9_gram184_checked : box12133_9_gram184.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram170_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram184_run box12133_9_gram184_left_eq box12133_9_gram184_right_eq box12133_9_gram185_checked box12133_9_gram190_checked

def box12133_9_gram170 : Tree 12 := .split 1 0x9184 1 10 (92379220116636) box12133_9_gram171 box12133_9_gram184
private theorem box12133_9_gram170_checked : box12133_9_gram170.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram169_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram170_run box12133_9_gram170_left_eq box12133_9_gram170_right_eq box12133_9_gram171_checked box12133_9_gram184_checked

private def box12133_9_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram169_right.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_9_gram193_run0 : Option (Grid 12) := box12133_9_gram193_run0Rows.map Grid.ofRows
private theorem box12133_9_gram193_run0_eq : (box12133_9_gram169_right.bind (run row12133Orientation.signs 1 0xb498)) = box12133_9_gram193_run0 := by decide +kernel

private theorem box12133_9_gram193_run : box12133_9_gram169_right.bind (run row12133Orientation.signs 1 0xb498) = box12133_9_gram193_run0 :=
  box12133_9_gram193_run0_eq

private def box12133_9_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram193_run0 0 0 1 10 (92379220116636) false).map Grid.toRows)
private def box12133_9_gram193_left : Option (Grid 12) := box12133_9_gram193_leftRows.map Grid.ofRows
private theorem box12133_9_gram193_left_eq : splitChild? row12133Orientation.signs box12133_9_gram193_run0 0 0 1 10 (92379220116636) false = box12133_9_gram193_left := by decide +kernel

private def box12133_9_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram193_run0 0 0 1 10 (92379220116636) true).map Grid.toRows)
private def box12133_9_gram193_right : Option (Grid 12) := box12133_9_gram193_rightRows.map Grid.ofRows
private theorem box12133_9_gram193_right_eq : splitChild? row12133Orientation.signs box12133_9_gram193_run0 0 0 1 10 (92379220116636) true = box12133_9_gram193_right := by decide +kernel

private theorem box12133_9_gram194_run : box12133_9_gram193_left.bind (run row12133Orientation.signs 0 0x0) = box12133_9_gram193_left :=
  run_from_zero row12133Orientation.signs 0 box12133_9_gram193_left

private def box12133_9_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram193_left 0 0 1 8 (140016987361936) false).map Grid.toRows)
private def box12133_9_gram194_left : Option (Grid 12) := box12133_9_gram194_leftRows.map Grid.ofRows
private theorem box12133_9_gram194_left_eq : splitChild? row12133Orientation.signs box12133_9_gram193_left 0 0 1 8 (140016987361936) false = box12133_9_gram194_left := by decide +kernel

private def box12133_9_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram193_left 0 0 1 8 (140016987361936) true).map Grid.toRows)
private def box12133_9_gram194_right : Option (Grid 12) := box12133_9_gram194_rightRows.map Grid.ofRows
private theorem box12133_9_gram194_right_eq : splitChild? row12133Orientation.signs box12133_9_gram193_left 0 0 1 8 (140016987361936) true = box12133_9_gram194_right := by decide +kernel

private def box12133_9_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram194_left.bind (run row12133Orientation.signs 11 0x5183b580539890b4ba849384b08443814081a8418031))).map Grid.toRows)
private def box12133_9_gram195_run0 : Option (Grid 12) := box12133_9_gram195_run0Rows.map Grid.ofRows
private theorem box12133_9_gram195_run0_eq : (box12133_9_gram194_left.bind (run row12133Orientation.signs 11 0x5183b580539890b4ba849384b08443814081a8418031)) = box12133_9_gram195_run0 := by decide +kernel

private theorem box12133_9_gram195_run : box12133_9_gram194_left.bind (run row12133Orientation.signs 11 0x5183b580539890b4ba849384b08443814081a8418031) = box12133_9_gram195_run0 :=
  box12133_9_gram195_run0_eq

private def box12133_9_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram195_run0 0 0 4 8 (80779089740227) false).map Grid.toRows)
private def box12133_9_gram195_left : Option (Grid 12) := box12133_9_gram195_leftRows.map Grid.ofRows
private theorem box12133_9_gram195_left_eq : splitChild? row12133Orientation.signs box12133_9_gram195_run0 0 0 4 8 (80779089740227) false = box12133_9_gram195_left := by decide +kernel

private def box12133_9_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram195_run0 0 0 4 8 (80779089740227) true).map Grid.toRows)
private def box12133_9_gram195_right : Option (Grid 12) := box12133_9_gram195_rightRows.map Grid.ofRows
private theorem box12133_9_gram195_right_eq : splitChild? row12133Orientation.signs box12133_9_gram195_run0 0 0 4 8 (80779089740227) true = box12133_9_gram195_right := by decide +kernel

private def box12133_9_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram195_left.bind (run row12133Orientation.signs 19 0xb08440b3b062b2a1a251ba41ba8551a4b384b18460b3518354b8b4985398b1989384b0844381))).map Grid.toRows)
private def box12133_9_gram196_run0 : Option (Grid 12) := box12133_9_gram196_run0Rows.map Grid.ofRows
private theorem box12133_9_gram196_run0_eq : (box12133_9_gram195_left.bind (run row12133Orientation.signs 19 0xb08440b3b062b2a1a251ba41ba8551a4b384b18460b3518354b8b4985398b1989384b0844381)) = box12133_9_gram196_run0 := by decide +kernel

private theorem box12133_9_gram196_run : box12133_9_gram195_left.bind (run row12133Orientation.signs 19 0xb08440b3b062b2a1a251ba41ba8551a4b384b18460b3518354b8b4985398b1989384b0844381) = box12133_9_gram196_run0 :=
  box12133_9_gram196_run0_eq

def box12133_9_gram196 : Tree 12 := .close 19 0xb08440b3b062b2a1a251ba41ba8551a4b384b18460b3518354b8b4985398b1989384b0844381
private theorem box12133_9_gram196_checked : box12133_9_gram196.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram195_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram196_run (by decide +kernel)

private def box12133_9_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram195_right.bind (run row12133Orientation.signs 22 0x21802130321021b772b682a5a2b1b7a1b2a1a251ba41b7315180b498b19851985098ba85918490844081a841))).map Grid.toRows)
private def box12133_9_gram197_run0 : Option (Grid 12) := box12133_9_gram197_run0Rows.map Grid.ofRows
private theorem box12133_9_gram197_run0_eq : (box12133_9_gram195_right.bind (run row12133Orientation.signs 22 0x21802130321021b772b682a5a2b1b7a1b2a1a251ba41b7315180b498b19851985098ba85918490844081a841)) = box12133_9_gram197_run0 := by decide +kernel

private theorem box12133_9_gram197_run : box12133_9_gram195_right.bind (run row12133Orientation.signs 22 0x21802130321021b772b682a5a2b1b7a1b2a1a251ba41b7315180b498b19851985098ba85918490844081a841) = box12133_9_gram197_run0 :=
  box12133_9_gram197_run0_eq

def box12133_9_gram197 : Tree 12 := .close 22 0x21802130321021b772b682a5a2b1b7a1b2a1a251ba41b7315180b498b19851985098ba85918490844081a841
private theorem box12133_9_gram197_checked : box12133_9_gram197.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram195_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram197_run (by decide +kernel)

def box12133_9_gram195 : Tree 12 := .split 11 0x5183b580539890b4ba849384b08443814081a8418031 4 8 (80779089740227) box12133_9_gram196 box12133_9_gram197
private theorem box12133_9_gram195_checked : box12133_9_gram195.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram194_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram195_run box12133_9_gram195_left_eq box12133_9_gram195_right_eq box12133_9_gram196_checked box12133_9_gram197_checked

private def box12133_9_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram194_right.bind (run row12133Orientation.signs 11 0x51839083b5805398ba849384b08443814081a8418031))).map Grid.toRows)
private def box12133_9_gram198_run0 : Option (Grid 12) := box12133_9_gram198_run0Rows.map Grid.ofRows
private theorem box12133_9_gram198_run0_eq : (box12133_9_gram194_right.bind (run row12133Orientation.signs 11 0x51839083b5805398ba849384b08443814081a8418031)) = box12133_9_gram198_run0 := by decide +kernel

private theorem box12133_9_gram198_run : box12133_9_gram194_right.bind (run row12133Orientation.signs 11 0x51839083b5805398ba849384b08443814081a8418031) = box12133_9_gram198_run0 :=
  box12133_9_gram198_run0_eq

private def box12133_9_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram198_run0 0 0 4 8 (80779089740227) false).map Grid.toRows)
private def box12133_9_gram198_left : Option (Grid 12) := box12133_9_gram198_leftRows.map Grid.ofRows
private theorem box12133_9_gram198_left_eq : splitChild? row12133Orientation.signs box12133_9_gram198_run0 0 0 4 8 (80779089740227) false = box12133_9_gram198_left := by decide +kernel

private def box12133_9_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram198_run0 0 0 4 8 (80779089740227) true).map Grid.toRows)
private def box12133_9_gram198_right : Option (Grid 12) := box12133_9_gram198_rightRows.map Grid.ofRows
private theorem box12133_9_gram198_right_eq : splitChild? row12133Orientation.signs box12133_9_gram198_run0 0 0 4 8 (80779089740227) true = box12133_9_gram198_right := by decide +kernel

private def box12133_9_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram198_left.bind (run row12133Orientation.signs 26 0xa2b1a2512130321021b5b1a451a4b5a1b2a1a25154b8ba8551a45183b5a1ba4154b8b4985398b198ba859384b18491844381a841))).map Grid.toRows)
private def box12133_9_gram199_run0 : Option (Grid 12) := box12133_9_gram199_run0Rows.map Grid.ofRows
private theorem box12133_9_gram199_run0_eq : (box12133_9_gram198_left.bind (run row12133Orientation.signs 26 0xa2b1a2512130321021b5b1a451a4b5a1b2a1a25154b8ba8551a45183b5a1ba4154b8b4985398b198ba859384b18491844381a841)) = box12133_9_gram199_run0 := by decide +kernel

private theorem box12133_9_gram199_run : box12133_9_gram198_left.bind (run row12133Orientation.signs 26 0xa2b1a2512130321021b5b1a451a4b5a1b2a1a25154b8ba8551a45183b5a1ba4154b8b4985398b198ba859384b18491844381a841) = box12133_9_gram199_run0 :=
  box12133_9_gram199_run0_eq

def box12133_9_gram199 : Tree 12 := .close 26 0xa2b1a2512130321021b5b1a451a4b5a1b2a1a25154b8ba8551a45183b5a1ba4154b8b4985398b198ba859384b18491844381a841
private theorem box12133_9_gram199_checked : box12133_9_gram199.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram198_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram199_run (by decide +kernel)

private def box12133_9_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram198_right.bind (run row12133Orientation.signs 21 0x21a5a1b451a4a2b154b8b5985198ba85a8b4b1a4b5a1b2a1ba419580b498b198ba85918490844081a841))).map Grid.toRows)
private def box12133_9_gram200_run0 : Option (Grid 12) := box12133_9_gram200_run0Rows.map Grid.ofRows
private theorem box12133_9_gram200_run0_eq : (box12133_9_gram198_right.bind (run row12133Orientation.signs 21 0x21a5a1b451a4a2b154b8b5985198ba85a8b4b1a4b5a1b2a1ba419580b498b198ba85918490844081a841)) = box12133_9_gram200_run0 := by decide +kernel

private theorem box12133_9_gram200_run : box12133_9_gram198_right.bind (run row12133Orientation.signs 21 0x21a5a1b451a4a2b154b8b5985198ba85a8b4b1a4b5a1b2a1ba419580b498b198ba85918490844081a841) = box12133_9_gram200_run0 :=
  box12133_9_gram200_run0_eq

def box12133_9_gram200 : Tree 12 := .close 21 0x21a5a1b451a4a2b154b8b5985198ba85a8b4b1a4b5a1b2a1ba419580b498b198ba85918490844081a841
private theorem box12133_9_gram200_checked : box12133_9_gram200.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram198_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram200_run (by decide +kernel)

def box12133_9_gram198 : Tree 12 := .split 11 0x51839083b5805398ba849384b08443814081a8418031 4 8 (80779089740227) box12133_9_gram199 box12133_9_gram200
private theorem box12133_9_gram198_checked : box12133_9_gram198.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram194_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram198_run box12133_9_gram198_left_eq box12133_9_gram198_right_eq box12133_9_gram199_checked box12133_9_gram200_checked

def box12133_9_gram194 : Tree 12 := .split 0 0x0 1 8 (140016987361936) box12133_9_gram195 box12133_9_gram198
private theorem box12133_9_gram194_checked : box12133_9_gram194.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram193_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram194_run box12133_9_gram194_left_eq box12133_9_gram194_right_eq box12133_9_gram195_checked box12133_9_gram198_checked

private theorem box12133_9_gram201_run : box12133_9_gram193_right.bind (run row12133Orientation.signs 0 0x0) = box12133_9_gram193_right :=
  run_from_zero row12133Orientation.signs 0 box12133_9_gram193_right

private def box12133_9_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram193_right 0 0 1 8 (140016987361936) false).map Grid.toRows)
private def box12133_9_gram201_left : Option (Grid 12) := box12133_9_gram201_leftRows.map Grid.ofRows
private theorem box12133_9_gram201_left_eq : splitChild? row12133Orientation.signs box12133_9_gram193_right 0 0 1 8 (140016987361936) false = box12133_9_gram201_left := by decide +kernel

private def box12133_9_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram193_right 0 0 1 8 (140016987361936) true).map Grid.toRows)
private def box12133_9_gram201_right : Option (Grid 12) := box12133_9_gram201_rightRows.map Grid.ofRows
private theorem box12133_9_gram201_right_eq : splitChild? row12133Orientation.signs box12133_9_gram193_right 0 0 1 8 (140016987361936) true = box12133_9_gram201_right := by decide +kernel

private def box12133_9_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram201_left.bind (run row12133Orientation.signs 32 0xb120b21021bab198ba85918551a4b052b2a1b581a251ba4154b8b1989185b1a451a4b58154b8ba8551a4b58154b8b1a451a4b5a154b8ba85b5a1ba415198ba85b1a451a49580a84054b85098ba859084a041b580b19890b4ba849184b0844081a8418031))).map Grid.toRows)
private def box12133_9_gram202_run0 : Option (Grid 12) := box12133_9_gram202_run0Rows.map Grid.ofRows
private theorem box12133_9_gram202_run0_eq : (box12133_9_gram201_left.bind (run row12133Orientation.signs 32 0xb120b21021bab198ba85918551a4b052b2a1b581a251ba4154b8b1989185b1a451a4b58154b8ba8551a4b58154b8b1a451a4b5a154b8ba85b5a1ba415198ba85b1a451a49580a84054b85098ba859084a041b580b19890b4ba849184b0844081a8418031)) = box12133_9_gram202_run0 := by decide +kernel

private def box12133_9_gram202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram202_run0.bind (run row12133Orientation.signs 18 0xb120b21021bab198ba85918551a4b052b2a1b581a251ba4154b8b1989185b1a451a4b581))).map Grid.toRows)
private def box12133_9_gram202_run32 : Option (Grid 12) := box12133_9_gram202_run32Rows.map Grid.ofRows
private theorem box12133_9_gram202_run32_eq : (box12133_9_gram202_run0.bind (run row12133Orientation.signs 18 0xb120b21021bab198ba85918551a4b052b2a1b581a251ba4154b8b1989185b1a451a4b581)) = box12133_9_gram202_run32 := by decide +kernel

private theorem box12133_9_gram202_run : box12133_9_gram201_left.bind (run row12133Orientation.signs 50 0xb120b21021bab198ba85918551a4b052b2a1b581a251ba4154b8b1989185b1a451a4b58154b8ba8551a4b58154b8b1a451a4b5a154b8ba85b5a1ba415198ba85b1a451a49580a84054b85098ba859084a041b580b19890b4ba849184b0844081a8418031) = box12133_9_gram202_run32 :=
  run_from_eq row12133Orientation.signs 32 18 0xb120b21021bab198ba85918551a4b052b2a1b581a251ba4154b8b1989185b1a451a4b58154b8ba8551a4b58154b8b1a451a4b5a154b8ba85b5a1ba415198ba85b1a451a49580a84054b85098ba859084a041b580b19890b4ba849184b0844081a8418031 box12133_9_gram202_run0_eq (box12133_9_gram202_run32_eq)

def box12133_9_gram202 : Tree 12 := .close 50 0xb120b21021bab198ba85918551a4b052b2a1b581a251ba4154b8b1989185b1a451a4b58154b8ba8551a4b58154b8b1a451a4b5a154b8ba85b5a1ba415198ba85b1a451a49580a84054b85098ba859084a041b580b19890b4ba849184b0844081a8418031
private theorem box12133_9_gram202_checked : box12133_9_gram202.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram201_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram202_run (by decide +kernel)

private def box12133_9_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram201_right.bind (run row12133Orientation.signs 8 0xb1a4ba85b580ba84b0844081a8418031))).map Grid.toRows)
private def box12133_9_gram203_run0 : Option (Grid 12) := box12133_9_gram203_run0Rows.map Grid.ofRows
private theorem box12133_9_gram203_run0_eq : (box12133_9_gram201_right.bind (run row12133Orientation.signs 8 0xb1a4ba85b580ba84b0844081a8418031)) = box12133_9_gram203_run0 := by decide +kernel

private theorem box12133_9_gram203_run : box12133_9_gram201_right.bind (run row12133Orientation.signs 8 0xb1a4ba85b580ba84b0844081a8418031) = box12133_9_gram203_run0 :=
  box12133_9_gram203_run0_eq

private def box12133_9_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram203_run0 0 0 4 8 (80779089740227) false).map Grid.toRows)
private def box12133_9_gram203_left : Option (Grid 12) := box12133_9_gram203_leftRows.map Grid.ofRows
private theorem box12133_9_gram203_left_eq : splitChild? row12133Orientation.signs box12133_9_gram203_run0 0 0 4 8 (80779089740227) false = box12133_9_gram203_left := by decide +kernel

private def box12133_9_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram203_run0 0 0 4 8 (80779089740227) true).map Grid.toRows)
private def box12133_9_gram203_right : Option (Grid 12) := box12133_9_gram203_rightRows.map Grid.ofRows
private theorem box12133_9_gram203_right_eq : splitChild? row12133Orientation.signs box12133_9_gram203_run0 0 0 4 8 (80779089740227) true = box12133_9_gram203_right := by decide +kernel

private def box12133_9_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram203_left.bind (run row12133Orientation.signs 19 0xb198b1a591a5a1b4b5a4b1a451a45183ba41a94154b8b4985398ba859384b18491844381a841))).map Grid.toRows)
private def box12133_9_gram204_run0 : Option (Grid 12) := box12133_9_gram204_run0Rows.map Grid.ofRows
private theorem box12133_9_gram204_run0_eq : (box12133_9_gram203_left.bind (run row12133Orientation.signs 19 0xb198b1a591a5a1b4b5a4b1a451a45183ba41a94154b8b4985398ba859384b18491844381a841)) = box12133_9_gram204_run0 := by decide +kernel

private theorem box12133_9_gram204_run : box12133_9_gram203_left.bind (run row12133Orientation.signs 19 0xb198b1a591a5a1b4b5a4b1a451a45183ba41a94154b8b4985398ba859384b18491844381a841) = box12133_9_gram204_run0 :=
  box12133_9_gram204_run0_eq

def box12133_9_gram204 : Tree 12 := .close 19 0xb198b1a591a5a1b4b5a4b1a451a45183ba41a94154b8b4985398ba859384b18491844381a841
private theorem box12133_9_gram204_checked : box12133_9_gram204.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram203_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram204_run (by decide +kernel)

private def box12133_9_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram203_right.bind (run row12133Orientation.signs 8 0x41b8b19881b4b1a4b498ba859184a841))).map Grid.toRows)
private def box12133_9_gram205_run0 : Option (Grid 12) := box12133_9_gram205_run0Rows.map Grid.ofRows
private theorem box12133_9_gram205_run0_eq : (box12133_9_gram203_right.bind (run row12133Orientation.signs 8 0x41b8b19881b4b1a4b498ba859184a841)) = box12133_9_gram205_run0 := by decide +kernel

private theorem box12133_9_gram205_run : box12133_9_gram203_right.bind (run row12133Orientation.signs 8 0x41b8b19881b4b1a4b498ba859184a841) = box12133_9_gram205_run0 :=
  box12133_9_gram205_run0_eq

def box12133_9_gram205 : Tree 12 := .close 8 0x41b8b19881b4b1a4b498ba859184a841
private theorem box12133_9_gram205_checked : box12133_9_gram205.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram203_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram205_run (by decide +kernel)

def box12133_9_gram203 : Tree 12 := .split 8 0xb1a4ba85b580ba84b0844081a8418031 4 8 (80779089740227) box12133_9_gram204 box12133_9_gram205
private theorem box12133_9_gram203_checked : box12133_9_gram203.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram201_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram203_run box12133_9_gram203_left_eq box12133_9_gram203_right_eq box12133_9_gram204_checked box12133_9_gram205_checked

def box12133_9_gram201 : Tree 12 := .split 0 0x0 1 8 (140016987361936) box12133_9_gram202 box12133_9_gram203
private theorem box12133_9_gram201_checked : box12133_9_gram201.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram193_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram201_run box12133_9_gram201_left_eq box12133_9_gram201_right_eq box12133_9_gram202_checked box12133_9_gram203_checked

def box12133_9_gram193 : Tree 12 := .split 1 0xb498 1 10 (92379220116636) box12133_9_gram194 box12133_9_gram201
private theorem box12133_9_gram193_checked : box12133_9_gram193.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram169_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram193_run box12133_9_gram193_left_eq box12133_9_gram193_right_eq box12133_9_gram194_checked box12133_9_gram201_checked

def box12133_9_gram169 : Tree 12 := .split 0 0x0 4 8 (61625195447456) box12133_9_gram170 box12133_9_gram193
theorem box12133_9_gram169_checked : box12133_9_gram169.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram168_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram169_run box12133_9_gram169_left_eq box12133_9_gram169_right_eq box12133_9_gram170_checked box12133_9_gram193_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
