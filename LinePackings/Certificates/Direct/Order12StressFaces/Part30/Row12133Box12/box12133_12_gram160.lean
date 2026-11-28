module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box12.Bounds

/-! # Gram checks for row 12133 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_12_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram159_left.bind (run row12133Orientation.signs 2 0x74a142a1))).map Grid.toRows)
private def box12133_12_gram160_run0 : Option (Grid 12) := box12133_12_gram160_run0Rows.map Grid.ofRows
private theorem box12133_12_gram160_run0_eq : (box12133_12_gram159_left.bind (run row12133Orientation.signs 2 0x74a142a1)) = box12133_12_gram160_run0 := by decide +kernel

private theorem box12133_12_gram160_run : box12133_12_gram159_left.bind (run row12133Orientation.signs 2 0x74a142a1) = box12133_12_gram160_run0 :=
  box12133_12_gram160_run0_eq

private def box12133_12_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram160_run0 0 0 1 8 (186348308375781) false).map Grid.toRows)
private def box12133_12_gram160_left : Option (Grid 12) := box12133_12_gram160_leftRows.map Grid.ofRows
private theorem box12133_12_gram160_left_eq : splitChild? row12133Orientation.signs box12133_12_gram160_run0 0 0 1 8 (186348308375781) false = box12133_12_gram160_left := by decide +kernel

private def box12133_12_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram160_run0 0 0 1 8 (186348308375781) true).map Grid.toRows)
private def box12133_12_gram160_right : Option (Grid 12) := box12133_12_gram160_rightRows.map Grid.ofRows
private theorem box12133_12_gram160_right_eq : splitChild? row12133Orientation.signs box12133_12_gram160_run0 0 0 1 8 (186348308375781) true = box12133_12_gram160_right := by decide +kernel

private def box12133_12_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram160_left.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_12_gram161_run0 : Option (Grid 12) := box12133_12_gram161_run0Rows.map Grid.ofRows
private theorem box12133_12_gram161_run0_eq : (box12133_12_gram160_left.bind (run row12133Orientation.signs 1 0x8031)) = box12133_12_gram161_run0 := by decide +kernel

private theorem box12133_12_gram161_run : box12133_12_gram160_left.bind (run row12133Orientation.signs 1 0x8031) = box12133_12_gram161_run0 :=
  box12133_12_gram161_run0_eq

private def box12133_12_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram161_run0 0 0 4 8 (85097288836062) false).map Grid.toRows)
private def box12133_12_gram161_left : Option (Grid 12) := box12133_12_gram161_leftRows.map Grid.ofRows
private theorem box12133_12_gram161_left_eq : splitChild? row12133Orientation.signs box12133_12_gram161_run0 0 0 4 8 (85097288836062) false = box12133_12_gram161_left := by decide +kernel

private def box12133_12_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram161_run0 0 0 4 8 (85097288836062) true).map Grid.toRows)
private def box12133_12_gram161_right : Option (Grid 12) := box12133_12_gram161_rightRows.map Grid.ofRows
private theorem box12133_12_gram161_right_eq : splitChild? row12133Orientation.signs box12133_12_gram161_run0 0 0 4 8 (85097288836062) true = box12133_12_gram161_right := by decide +kernel

private def box12133_12_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram161_left.bind (run row12133Orientation.signs 18 0x54b85183b58053989384b04390314031b38443b1b384938443b1b384b184b498b1984381))).map Grid.toRows)
private def box12133_12_gram162_run0 : Option (Grid 12) := box12133_12_gram162_run0Rows.map Grid.ofRows
private theorem box12133_12_gram162_run0_eq : (box12133_12_gram161_left.bind (run row12133Orientation.signs 18 0x54b85183b58053989384b04390314031b38443b1b384938443b1b384b184b498b1984381)) = box12133_12_gram162_run0 := by decide +kernel

private theorem box12133_12_gram162_run : box12133_12_gram161_left.bind (run row12133Orientation.signs 18 0x54b85183b58053989384b04390314031b38443b1b384938443b1b384b184b498b1984381) = box12133_12_gram162_run0 :=
  box12133_12_gram162_run0_eq

private def box12133_12_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram162_run0 0 0 1 10 (37963310762219) false).map Grid.toRows)
private def box12133_12_gram162_left : Option (Grid 12) := box12133_12_gram162_leftRows.map Grid.ofRows
private theorem box12133_12_gram162_left_eq : splitChild? row12133Orientation.signs box12133_12_gram162_run0 0 0 1 10 (37963310762219) false = box12133_12_gram162_left := by decide +kernel

private def box12133_12_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram162_run0 0 0 1 10 (37963310762219) true).map Grid.toRows)
private def box12133_12_gram162_right : Option (Grid 12) := box12133_12_gram162_rightRows.map Grid.ofRows
private theorem box12133_12_gram162_right_eq : splitChild? row12133Orientation.signs box12133_12_gram162_run0 0 0 1 10 (37963310762219) true = box12133_12_gram162_right := by decide +kernel

private def box12133_12_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram162_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_12_gram163_run0 : Option (Grid 12) := box12133_12_gram163_run0Rows.map Grid.ofRows
private theorem box12133_12_gram163_run0_eq : (box12133_12_gram162_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_12_gram163_run0 := by decide +kernel

private theorem box12133_12_gram163_run : box12133_12_gram162_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_12_gram163_run0 :=
  box12133_12_gram163_run0_eq

private def box12133_12_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram163_run0 0 0 1 8 (175227187599351) false).map Grid.toRows)
private def box12133_12_gram163_left : Option (Grid 12) := box12133_12_gram163_leftRows.map Grid.ofRows
private theorem box12133_12_gram163_left_eq : splitChild? row12133Orientation.signs box12133_12_gram163_run0 0 0 1 8 (175227187599351) false = box12133_12_gram163_left := by decide +kernel

private def box12133_12_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram163_run0 0 0 1 8 (175227187599351) true).map Grid.toRows)
private def box12133_12_gram163_right : Option (Grid 12) := box12133_12_gram163_rightRows.map Grid.ofRows
private theorem box12133_12_gram163_right_eq : splitChild? row12133Orientation.signs box12133_12_gram163_run0 0 0 1 8 (175227187599351) true = box12133_12_gram163_right := by decide +kernel

private def box12133_12_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram163_left.bind (run row12133Orientation.signs 28 0x40b8b07670836072b7a187a1a871ba5172b670b387a35183a3b1b7a1ba71ba51ba41b731b231b580538032404210b184b0844081a8418031))).map Grid.toRows)
private def box12133_12_gram164_run0 : Option (Grid 12) := box12133_12_gram164_run0Rows.map Grid.ofRows
private theorem box12133_12_gram164_run0_eq : (box12133_12_gram163_left.bind (run row12133Orientation.signs 28 0x40b8b07670836072b7a187a1a871ba5172b670b387a35183a3b1b7a1ba71ba51ba41b731b231b580538032404210b184b0844081a8418031)) = box12133_12_gram164_run0 := by decide +kernel

private theorem box12133_12_gram164_run : box12133_12_gram163_left.bind (run row12133Orientation.signs 28 0x40b8b07670836072b7a187a1a871ba5172b670b387a35183a3b1b7a1ba71ba51ba41b731b231b580538032404210b184b0844081a8418031) = box12133_12_gram164_run0 :=
  box12133_12_gram164_run0_eq

def box12133_12_gram164 : Tree 12 := .close 28 0x40b8b07670836072b7a187a1a871ba5172b670b387a35183a3b1b7a1ba71ba51ba41b731b231b580538032404210b184b0844081a8418031
private theorem box12133_12_gram164_checked : box12133_12_gram164.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram163_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram164_run (by decide +kernel)

private def box12133_12_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram163_right.bind (run row12133Orientation.signs 25 0xb0626032b2312130321021b3324021402130421042b340313240213042b343b132404210b384403143b1b198918440818031))).map Grid.toRows)
private def box12133_12_gram165_run0 : Option (Grid 12) := box12133_12_gram165_run0Rows.map Grid.ofRows
private theorem box12133_12_gram165_run0_eq : (box12133_12_gram163_right.bind (run row12133Orientation.signs 25 0xb0626032b2312130321021b3324021402130421042b340313240213042b343b132404210b384403143b1b198918440818031)) = box12133_12_gram165_run0 := by decide +kernel

private theorem box12133_12_gram165_run : box12133_12_gram163_right.bind (run row12133Orientation.signs 25 0xb0626032b2312130321021b3324021402130421042b340313240213042b343b132404210b384403143b1b198918440818031) = box12133_12_gram165_run0 :=
  box12133_12_gram165_run0_eq

def box12133_12_gram165 : Tree 12 := .close 25 0xb0626032b2312130321021b3324021402130421042b340313240213042b343b132404210b384403143b1b198918440818031
private theorem box12133_12_gram165_checked : box12133_12_gram165.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram163_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram165_run (by decide +kernel)

def box12133_12_gram163 : Tree 12 := .split 1 0x42a1 1 8 (175227187599351) box12133_12_gram164 box12133_12_gram165
private theorem box12133_12_gram163_checked : box12133_12_gram163.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram162_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram163_run box12133_12_gram163_left_eq box12133_12_gram163_right_eq box12133_12_gram164_checked box12133_12_gram165_checked

private def box12133_12_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram162_right.bind (run row12133Orientation.signs 32 0x54b851a4b5a1ba5154b851a4b5a154b8ba8551a4b5a1ba5154b851a4b5a154b8ba8551a4b5a154b8ba8551a4b5a154b8ba8551a4b5a154b8ba8551a4b5a154b8ba8551a4b5a154b851a4b5a154b8ba85b5a1ba8551a4ba84a841))).map Grid.toRows)
private def box12133_12_gram166_run0 : Option (Grid 12) := box12133_12_gram166_run0Rows.map Grid.ofRows
private theorem box12133_12_gram166_run0_eq : (box12133_12_gram162_right.bind (run row12133Orientation.signs 32 0x54b851a4b5a1ba5154b851a4b5a154b8ba8551a4b5a1ba5154b851a4b5a154b8ba8551a4b5a154b8ba8551a4b5a154b8ba8551a4b5a154b8ba8551a4b5a154b8ba8551a4b5a154b851a4b5a154b8ba85b5a1ba8551a4ba84a841)) = box12133_12_gram166_run0 := by decide +kernel

private def box12133_12_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram166_run0.bind (run row12133Orientation.signs 13 0x54b851a4b5a1ba5154b851a4b5a154b8ba8551a4b5a1ba5154b8))).map Grid.toRows)
private def box12133_12_gram166_run32 : Option (Grid 12) := box12133_12_gram166_run32Rows.map Grid.ofRows
private theorem box12133_12_gram166_run32_eq : (box12133_12_gram166_run0.bind (run row12133Orientation.signs 13 0x54b851a4b5a1ba5154b851a4b5a154b8ba8551a4b5a1ba5154b8)) = box12133_12_gram166_run32 := by decide +kernel

private theorem box12133_12_gram166_run : box12133_12_gram162_right.bind (run row12133Orientation.signs 45 0x54b851a4b5a1ba5154b851a4b5a154b8ba8551a4b5a1ba5154b851a4b5a154b8ba8551a4b5a154b8ba8551a4b5a154b8ba8551a4b5a154b8ba8551a4b5a154b8ba8551a4b5a154b851a4b5a154b8ba85b5a1ba8551a4ba84a841) = box12133_12_gram166_run32 :=
  run_from_eq row12133Orientation.signs 32 13 0x54b851a4b5a1ba5154b851a4b5a154b8ba8551a4b5a1ba5154b851a4b5a154b8ba8551a4b5a154b8ba8551a4b5a154b8ba8551a4b5a154b8ba8551a4b5a154b8ba8551a4b5a154b851a4b5a154b8ba85b5a1ba8551a4ba84a841 box12133_12_gram166_run0_eq (box12133_12_gram166_run32_eq)

private def box12133_12_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram166_run32 0 0 1 8 (175227187599351) false).map Grid.toRows)
private def box12133_12_gram166_left : Option (Grid 12) := box12133_12_gram166_leftRows.map Grid.ofRows
private theorem box12133_12_gram166_left_eq : splitChild? row12133Orientation.signs box12133_12_gram166_run32 0 0 1 8 (175227187599351) false = box12133_12_gram166_left := by decide +kernel

private def box12133_12_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram166_run32 0 0 1 8 (175227187599351) true).map Grid.toRows)
private def box12133_12_gram166_right : Option (Grid 12) := box12133_12_gram166_rightRows.map Grid.ofRows
private theorem box12133_12_gram166_right_eq : splitChild? row12133Orientation.signs box12133_12_gram166_run32 0 0 1 8 (175227187599351) true = box12133_12_gram166_right := by decide +kernel

private def box12133_12_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram166_left.bind (run row12133Orientation.signs 28 0x8021218021308210321082a521a551a4a2b12130321054b821b772b6b7a6b7a1b5a1b2a1a251ba41b198a6b7ba85ba849184b7a1a8418031))).map Grid.toRows)
private def box12133_12_gram167_run0 : Option (Grid 12) := box12133_12_gram167_run0Rows.map Grid.ofRows
private theorem box12133_12_gram167_run0_eq : (box12133_12_gram166_left.bind (run row12133Orientation.signs 28 0x8021218021308210321082a521a551a4a2b12130321054b821b772b6b7a6b7a1b5a1b2a1a251ba41b198a6b7ba85ba849184b7a1a8418031)) = box12133_12_gram167_run0 := by decide +kernel

private theorem box12133_12_gram167_run : box12133_12_gram166_left.bind (run row12133Orientation.signs 28 0x8021218021308210321082a521a551a4a2b12130321054b821b772b6b7a6b7a1b5a1b2a1a251ba41b198a6b7ba85ba849184b7a1a8418031) = box12133_12_gram167_run0 :=
  box12133_12_gram167_run0_eq

def box12133_12_gram167 : Tree 12 := .close 28 0x8021218021308210321082a521a551a4a2b12130321054b821b772b6b7a6b7a1b5a1b2a1a251ba41b198a6b7ba85ba849184b7a1a8418031
private theorem box12133_12_gram167_checked : box12133_12_gram167.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram166_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram167_run (by decide +kernel)

private def box12133_12_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram166_right.bind (run row12133Orientation.signs 32 0x60b26072b2a1a271ba51a2512130321021ba72b6ba85a8b451a470b35183b04343b1b7a1b2a1a271a25140312130321054b8539821b772b6b7a6ba85a8b451a4b3849384518343b1b7a1b5a1b2a1a251ba41538054b85398b1985098a6b7b7a6ba8551a4ba84b38493849184908451839043b7a1b5a143814081ba51a8418031))).map Grid.toRows)
private def box12133_12_gram168_run0 : Option (Grid 12) := box12133_12_gram168_run0Rows.map Grid.ofRows
private theorem box12133_12_gram168_run0_eq : (box12133_12_gram166_right.bind (run row12133Orientation.signs 32 0x60b26072b2a1a271ba51a2512130321021ba72b6ba85a8b451a470b35183b04343b1b7a1b2a1a271a25140312130321054b8539821b772b6b7a6ba85a8b451a4b3849384518343b1b7a1b5a1b2a1a251ba41538054b85398b1985098a6b7b7a6ba8551a4ba84b38493849184908451839043b7a1b5a143814081ba51a8418031)) = box12133_12_gram168_run0 := by decide +kernel

private def box12133_12_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram168_run0.bind (run row12133Orientation.signs 32 0x60b26072b2a1a271ba51a2512130321021ba72b6ba85a8b451a470b35183b04343b1b7a1b2a1a271a25140312130321054b8539821b772b6b7a6ba85a8b451a4))).map Grid.toRows)
private def box12133_12_gram168_run32 : Option (Grid 12) := box12133_12_gram168_run32Rows.map Grid.ofRows
private theorem box12133_12_gram168_run32_eq : (box12133_12_gram168_run0.bind (run row12133Orientation.signs 32 0x60b26072b2a1a271ba51a2512130321021ba72b6ba85a8b451a470b35183b04343b1b7a1b2a1a271a25140312130321054b8539821b772b6b7a6ba85a8b451a4)) = box12133_12_gram168_run32 := by decide +kernel

private theorem box12133_12_gram168_run : box12133_12_gram166_right.bind (run row12133Orientation.signs 64 0x60b26072b2a1a271ba51a2512130321021ba72b6ba85a8b451a470b35183b04343b1b7a1b2a1a271a25140312130321054b8539821b772b6b7a6ba85a8b451a4b3849384518343b1b7a1b5a1b2a1a251ba41538054b85398b1985098a6b7b7a6ba8551a4ba84b38493849184908451839043b7a1b5a143814081ba51a8418031) = box12133_12_gram168_run32 :=
  run_from_eq row12133Orientation.signs 32 32 0x60b26072b2a1a271ba51a2512130321021ba72b6ba85a8b451a470b35183b04343b1b7a1b2a1a271a25140312130321054b8539821b772b6b7a6ba85a8b451a4b3849384518343b1b7a1b5a1b2a1a251ba41538054b85398b1985098a6b7b7a6ba8551a4ba84b38493849184908451839043b7a1b5a143814081ba51a8418031 box12133_12_gram168_run0_eq (box12133_12_gram168_run32_eq)

def box12133_12_gram168 : Tree 12 := .close 64 0x60b26072b2a1a271ba51a2512130321021ba72b6ba85a8b451a470b35183b04343b1b7a1b2a1a271a25140312130321054b8539821b772b6b7a6ba85a8b451a4b3849384518343b1b7a1b5a1b2a1a251ba41538054b85398b1985098a6b7b7a6ba8551a4ba84b38493849184908451839043b7a1b5a143814081ba51a8418031
private theorem box12133_12_gram168_checked : box12133_12_gram168.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram166_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram168_run (by decide +kernel)

def box12133_12_gram166 : Tree 12 := .split 45 0x54b851a4b5a1ba5154b851a4b5a154b8ba8551a4b5a1ba5154b851a4b5a154b8ba8551a4b5a154b8ba8551a4b5a154b8ba8551a4b5a154b8ba8551a4b5a154b8ba8551a4b5a154b851a4b5a154b8ba85b5a1ba8551a4ba84a841 1 8 (175227187599351) box12133_12_gram167 box12133_12_gram168
private theorem box12133_12_gram166_checked : box12133_12_gram166.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram162_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram166_run box12133_12_gram166_left_eq box12133_12_gram166_right_eq box12133_12_gram167_checked box12133_12_gram168_checked

def box12133_12_gram162 : Tree 12 := .split 18 0x54b85183b58053989384b04390314031b38443b1b384938443b1b384b184b498b1984381 1 10 (37963310762219) box12133_12_gram163 box12133_12_gram166
private theorem box12133_12_gram162_checked : box12133_12_gram162.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram161_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram162_run box12133_12_gram162_left_eq box12133_12_gram162_right_eq box12133_12_gram163_checked box12133_12_gram166_checked

private def box12133_12_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram161_right.bind (run row12133Orientation.signs 25 0x87b45183b7a1ba51b580539893845183b04343b1b38474b143b1ba71ba41b731b4985398b198ba84b3849384918443814081))).map Grid.toRows)
private def box12133_12_gram169_run0 : Option (Grid 12) := box12133_12_gram169_run0Rows.map Grid.ofRows
private theorem box12133_12_gram169_run0_eq : (box12133_12_gram161_right.bind (run row12133Orientation.signs 25 0x87b45183b7a1ba51b580539893845183b04343b1b38474b143b1ba71ba41b731b4985398b198ba84b3849384918443814081)) = box12133_12_gram169_run0 := by decide +kernel

private theorem box12133_12_gram169_run : box12133_12_gram161_right.bind (run row12133Orientation.signs 25 0x87b45183b7a1ba51b580539893845183b04343b1b38474b143b1ba71ba41b731b4985398b198ba84b3849384918443814081) = box12133_12_gram169_run0 :=
  box12133_12_gram169_run0_eq

private def box12133_12_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram169_run0 0 0 1 10 (37963310762219) false).map Grid.toRows)
private def box12133_12_gram169_left : Option (Grid 12) := box12133_12_gram169_leftRows.map Grid.ofRows
private theorem box12133_12_gram169_left_eq : splitChild? row12133Orientation.signs box12133_12_gram169_run0 0 0 1 10 (37963310762219) false = box12133_12_gram169_left := by decide +kernel

private def box12133_12_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram169_run0 0 0 1 10 (37963310762219) true).map Grid.toRows)
private def box12133_12_gram169_right : Option (Grid 12) := box12133_12_gram169_rightRows.map Grid.ofRows
private theorem box12133_12_gram169_right_eq : splitChild? row12133Orientation.signs box12133_12_gram169_run0 0 0 1 10 (37963310762219) true = box12133_12_gram169_right := by decide +kernel

private def box12133_12_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram169_left.bind (run row12133Orientation.signs 32 0xb08440b3b06243b140b1b2a1ba71a271a251b1302130321021b7518772b6b7a6b0766072b7a175a1b2a1ba71a2512130321021b7518772b6b7a6ba85ba84b7a175a1a871b271ba51a6b7518772b67083b7a187a1b27172b6ba8587b4b7a1b5a175a1b2a1ba71a871ba51a841))).map Grid.toRows)
private def box12133_12_gram170_run0 : Option (Grid 12) := box12133_12_gram170_run0Rows.map Grid.ofRows
private theorem box12133_12_gram170_run0_eq : (box12133_12_gram169_left.bind (run row12133Orientation.signs 32 0xb08440b3b06243b140b1b2a1ba71a271a251b1302130321021b7518772b6b7a6b0766072b7a175a1b2a1ba71a2512130321021b7518772b6b7a6ba85ba84b7a175a1a871b271ba51a6b7518772b67083b7a187a1b27172b6ba8587b4b7a1b5a175a1b2a1ba71a871ba51a841)) = box12133_12_gram170_run0 := by decide +kernel

private def box12133_12_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram170_run0.bind (run row12133Orientation.signs 22 0xb08440b3b06243b140b1b2a1ba71a271a251b1302130321021b7518772b6b7a6b0766072b7a175a1b2a1ba71))).map Grid.toRows)
private def box12133_12_gram170_run32 : Option (Grid 12) := box12133_12_gram170_run32Rows.map Grid.ofRows
private theorem box12133_12_gram170_run32_eq : (box12133_12_gram170_run0.bind (run row12133Orientation.signs 22 0xb08440b3b06243b140b1b2a1ba71a271a251b1302130321021b7518772b6b7a6b0766072b7a175a1b2a1ba71)) = box12133_12_gram170_run32 := by decide +kernel

private theorem box12133_12_gram170_run : box12133_12_gram169_left.bind (run row12133Orientation.signs 54 0xb08440b3b06243b140b1b2a1ba71a271a251b1302130321021b7518772b6b7a6b0766072b7a175a1b2a1ba71a2512130321021b7518772b6b7a6ba85ba84b7a175a1a871b271ba51a6b7518772b67083b7a187a1b27172b6ba8587b4b7a1b5a175a1b2a1ba71a871ba51a841) = box12133_12_gram170_run32 :=
  run_from_eq row12133Orientation.signs 32 22 0xb08440b3b06243b140b1b2a1ba71a271a251b1302130321021b7518772b6b7a6b0766072b7a175a1b2a1ba71a2512130321021b7518772b6b7a6ba85ba84b7a175a1a871b271ba51a6b7518772b67083b7a187a1b27172b6ba8587b4b7a1b5a175a1b2a1ba71a871ba51a841 box12133_12_gram170_run0_eq (box12133_12_gram170_run32_eq)

def box12133_12_gram170 : Tree 12 := .close 54 0xb08440b3b06243b140b1b2a1ba71a271a251b1302130321021b7518772b6b7a6b0766072b7a175a1b2a1ba71a2512130321021b7518772b6b7a6ba85ba84b7a175a1a871b271ba51a6b7518772b67083b7a187a1b27172b6ba8587b4b7a1b5a175a1b2a1ba71a871ba51a841
private theorem box12133_12_gram170_checked : box12133_12_gram170.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram169_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram170_run (by decide +kernel)

private def box12133_12_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram169_right.bind (run row12133Orientation.signs 6 0x87b4b7a1b5a1ba85ba41a841))).map Grid.toRows)
private def box12133_12_gram171_run0 : Option (Grid 12) := box12133_12_gram171_run0Rows.map Grid.ofRows
private theorem box12133_12_gram171_run0_eq : (box12133_12_gram169_right.bind (run row12133Orientation.signs 6 0x87b4b7a1b5a1ba85ba41a841)) = box12133_12_gram171_run0 := by decide +kernel

private theorem box12133_12_gram171_run : box12133_12_gram169_right.bind (run row12133Orientation.signs 6 0x87b4b7a1b5a1ba85ba41a841) = box12133_12_gram171_run0 :=
  box12133_12_gram171_run0_eq

private def box12133_12_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram171_run0 0 0 1 8 (175227187599351) false).map Grid.toRows)
private def box12133_12_gram171_left : Option (Grid 12) := box12133_12_gram171_leftRows.map Grid.ofRows
private theorem box12133_12_gram171_left_eq : splitChild? row12133Orientation.signs box12133_12_gram171_run0 0 0 1 8 (175227187599351) false = box12133_12_gram171_left := by decide +kernel

private def box12133_12_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram171_run0 0 0 1 8 (175227187599351) true).map Grid.toRows)
private def box12133_12_gram171_right : Option (Grid 12) := box12133_12_gram171_rightRows.map Grid.ofRows
private theorem box12133_12_gram171_right_eq : splitChild? row12133Orientation.signs box12133_12_gram171_run0 0 0 1 8 (175227187599351) true = box12133_12_gram171_right := by decide +kernel

private def box12133_12_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram171_left.bind (run row12133Orientation.signs 14 0x40b8b07660b3b7a1ba51b1989184b0845183708387a14081a8418031))).map Grid.toRows)
private def box12133_12_gram172_run0 : Option (Grid 12) := box12133_12_gram172_run0Rows.map Grid.ofRows
private theorem box12133_12_gram172_run0_eq : (box12133_12_gram171_left.bind (run row12133Orientation.signs 14 0x40b8b07660b3b7a1ba51b1989184b0845183708387a14081a8418031)) = box12133_12_gram172_run0 := by decide +kernel

private theorem box12133_12_gram172_run : box12133_12_gram171_left.bind (run row12133Orientation.signs 14 0x40b8b07660b3b7a1ba51b1989184b0845183708387a14081a8418031) = box12133_12_gram172_run0 :=
  box12133_12_gram172_run0_eq

def box12133_12_gram172 : Tree 12 := .close 14 0x40b8b07660b3b7a1ba51b1989184b0845183708387a14081a8418031
private theorem box12133_12_gram172_checked : box12133_12_gram172.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram171_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram172_run (by decide +kernel)

private def box12133_12_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram171_right.bind (run row12133Orientation.signs 22 0xb3212130321021b3321021b772b6b7a6b24343b1b7a1ba4132404210b198ba85b384918443814081a8418031))).map Grid.toRows)
private def box12133_12_gram173_run0 : Option (Grid 12) := box12133_12_gram173_run0Rows.map Grid.ofRows
private theorem box12133_12_gram173_run0_eq : (box12133_12_gram171_right.bind (run row12133Orientation.signs 22 0xb3212130321021b3321021b772b6b7a6b24343b1b7a1ba4132404210b198ba85b384918443814081a8418031)) = box12133_12_gram173_run0 := by decide +kernel

private theorem box12133_12_gram173_run : box12133_12_gram171_right.bind (run row12133Orientation.signs 22 0xb3212130321021b3321021b772b6b7a6b24343b1b7a1ba4132404210b198ba85b384918443814081a8418031) = box12133_12_gram173_run0 :=
  box12133_12_gram173_run0_eq

def box12133_12_gram173 : Tree 12 := .close 22 0xb3212130321021b3321021b772b6b7a6b24343b1b7a1ba4132404210b198ba85b384918443814081a8418031
private theorem box12133_12_gram173_checked : box12133_12_gram173.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram171_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram173_run (by decide +kernel)

def box12133_12_gram171 : Tree 12 := .split 6 0x87b4b7a1b5a1ba85ba41a841 1 8 (175227187599351) box12133_12_gram172 box12133_12_gram173
private theorem box12133_12_gram171_checked : box12133_12_gram171.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram169_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram171_run box12133_12_gram171_left_eq box12133_12_gram171_right_eq box12133_12_gram172_checked box12133_12_gram173_checked

def box12133_12_gram169 : Tree 12 := .split 25 0x87b45183b7a1ba51b580539893845183b04343b1b38474b143b1ba71ba41b731b4985398b198ba84b3849384918443814081 1 10 (37963310762219) box12133_12_gram170 box12133_12_gram171
private theorem box12133_12_gram169_checked : box12133_12_gram169.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram161_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram169_run box12133_12_gram169_left_eq box12133_12_gram169_right_eq box12133_12_gram170_checked box12133_12_gram171_checked

def box12133_12_gram161 : Tree 12 := .split 1 0x8031 4 8 (85097288836062) box12133_12_gram162 box12133_12_gram169
private theorem box12133_12_gram161_checked : box12133_12_gram161.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram160_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram161_run box12133_12_gram161_left_eq box12133_12_gram161_right_eq box12133_12_gram162_checked box12133_12_gram169_checked

private def box12133_12_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram160_right.bind (run row12133Orientation.signs 6 0x904140319184438140818031))).map Grid.toRows)
private def box12133_12_gram174_run0 : Option (Grid 12) := box12133_12_gram174_run0Rows.map Grid.ofRows
private theorem box12133_12_gram174_run0_eq : (box12133_12_gram160_right.bind (run row12133Orientation.signs 6 0x904140319184438140818031)) = box12133_12_gram174_run0 := by decide +kernel

private theorem box12133_12_gram174_run : box12133_12_gram160_right.bind (run row12133Orientation.signs 6 0x904140319184438140818031) = box12133_12_gram174_run0 :=
  box12133_12_gram174_run0_eq

private def box12133_12_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram174_run0 0 0 4 8 (85097288836062) false).map Grid.toRows)
private def box12133_12_gram174_left : Option (Grid 12) := box12133_12_gram174_leftRows.map Grid.ofRows
private theorem box12133_12_gram174_left_eq : splitChild? row12133Orientation.signs box12133_12_gram174_run0 0 0 4 8 (85097288836062) false = box12133_12_gram174_left := by decide +kernel

private def box12133_12_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram174_run0 0 0 4 8 (85097288836062) true).map Grid.toRows)
private def box12133_12_gram174_right : Option (Grid 12) := box12133_12_gram174_rightRows.map Grid.ofRows
private theorem box12133_12_gram174_right_eq : splitChild? row12133Orientation.signs box12133_12_gram174_run0 0 0 4 8 (85097288836062) true = box12133_12_gram174_right := by decide +kernel

private def box12133_12_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram174_left.bind (run row12133Orientation.signs 29 0xb0626032b2312130321021b32130321021b3b0433240213042b3b23132404210b384408343b180314031b198814343b1b498b198b38491848143))).map Grid.toRows)
private def box12133_12_gram175_run0 : Option (Grid 12) := box12133_12_gram175_run0Rows.map Grid.ofRows
private theorem box12133_12_gram175_run0_eq : (box12133_12_gram174_left.bind (run row12133Orientation.signs 29 0xb0626032b2312130321021b32130321021b3b0433240213042b3b23132404210b384408343b180314031b198814343b1b498b198b38491848143)) = box12133_12_gram175_run0 := by decide +kernel

private theorem box12133_12_gram175_run : box12133_12_gram174_left.bind (run row12133Orientation.signs 29 0xb0626032b2312130321021b32130321021b3b0433240213042b3b23132404210b384408343b180314031b198814343b1b498b198b38491848143) = box12133_12_gram175_run0 :=
  box12133_12_gram175_run0_eq

def box12133_12_gram175 : Tree 12 := .close 29 0xb0626032b2312130321021b32130321021b3b0433240213042b3b23132404210b384408343b180314031b198814343b1b498b198b38491848143
private theorem box12133_12_gram175_checked : box12133_12_gram175.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram174_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram175_run (by decide +kernel)

private def box12133_12_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram174_right.bind (run row12133Orientation.signs 7 0x4031b38443b1b384b498b1989184))).map Grid.toRows)
private def box12133_12_gram176_run0 : Option (Grid 12) := box12133_12_gram176_run0Rows.map Grid.ofRows
private theorem box12133_12_gram176_run0_eq : (box12133_12_gram174_right.bind (run row12133Orientation.signs 7 0x4031b38443b1b384b498b1989184)) = box12133_12_gram176_run0 := by decide +kernel

private theorem box12133_12_gram176_run : box12133_12_gram174_right.bind (run row12133Orientation.signs 7 0x4031b38443b1b384b498b1989184) = box12133_12_gram176_run0 :=
  box12133_12_gram176_run0_eq

private def box12133_12_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram176_run0 0 0 1 10 (37963310762219) false).map Grid.toRows)
private def box12133_12_gram176_left : Option (Grid 12) := box12133_12_gram176_leftRows.map Grid.ofRows
private theorem box12133_12_gram176_left_eq : splitChild? row12133Orientation.signs box12133_12_gram176_run0 0 0 1 10 (37963310762219) false = box12133_12_gram176_left := by decide +kernel

private def box12133_12_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram176_run0 0 0 1 10 (37963310762219) true).map Grid.toRows)
private def box12133_12_gram176_right : Option (Grid 12) := box12133_12_gram176_rightRows.map Grid.ofRows
private theorem box12133_12_gram176_right_eq : splitChild? row12133Orientation.signs box12133_12_gram176_run0 0 0 1 10 (37963310762219) true = box12133_12_gram176_right := by decide +kernel

private def box12133_12_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram176_left.bind (run row12133Orientation.signs 2 0xba8442a1))).map Grid.toRows)
private def box12133_12_gram177_run0 : Option (Grid 12) := box12133_12_gram177_run0Rows.map Grid.ofRows
private theorem box12133_12_gram177_run0_eq : (box12133_12_gram176_left.bind (run row12133Orientation.signs 2 0xba8442a1)) = box12133_12_gram177_run0 := by decide +kernel

private theorem box12133_12_gram177_run : box12133_12_gram176_left.bind (run row12133Orientation.signs 2 0xba8442a1) = box12133_12_gram177_run0 :=
  box12133_12_gram177_run0_eq

private def box12133_12_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram177_run0 0 0 1 8 (197469429152210) false).map Grid.toRows)
private def box12133_12_gram177_left : Option (Grid 12) := box12133_12_gram177_leftRows.map Grid.ofRows
private theorem box12133_12_gram177_left_eq : splitChild? row12133Orientation.signs box12133_12_gram177_run0 0 0 1 8 (197469429152210) false = box12133_12_gram177_left := by decide +kernel

private def box12133_12_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram177_run0 0 0 1 8 (197469429152210) true).map Grid.toRows)
private def box12133_12_gram177_right : Option (Grid 12) := box12133_12_gram177_rightRows.map Grid.ofRows
private theorem box12133_12_gram177_right_eq : splitChild? row12133Orientation.signs box12133_12_gram177_run0 0 0 1 8 (197469429152210) true = box12133_12_gram177_right := by decide +kernel

private def box12133_12_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram177_left.bind (run row12133Orientation.signs 32 0x80b440b3b062b2313240214021304210b38442b3607270a1403132402130421072b642b3a073a3b143b1b7a170a1ba51a041b231324021304210519842b35183a073a3b1403195805380324021304210539850983295b3849384908470b343b142a140319280213053983295b3849384908443b1b7a1ba71ba41b7314031b580958092805398b1985098b384938491849084b043438140818031))).map Grid.toRows)
private def box12133_12_gram178_run0 : Option (Grid 12) := box12133_12_gram178_run0Rows.map Grid.ofRows
private theorem box12133_12_gram178_run0_eq : (box12133_12_gram177_left.bind (run row12133Orientation.signs 32 0x80b440b3b062b2313240214021304210b38442b3607270a1403132402130421072b642b3a073a3b143b1b7a170a1ba51a041b231324021304210519842b35183a073a3b1403195805380324021304210539850983295b3849384908470b343b142a140319280213053983295b3849384908443b1b7a1ba71ba41b7314031b580958092805398b1985098b384938491849084b043438140818031)) = box12133_12_gram178_run0 := by decide +kernel

private def box12133_12_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram178_run0.bind (run row12133Orientation.signs 32 0x80b440b3b062b2313240214021304210b38442b3607270a1403132402130421072b642b3a073a3b143b1b7a170a1ba51a041b231324021304210519842b35183a073a3b1403195805380324021304210539850983295b3849384))).map Grid.toRows)
private def box12133_12_gram178_run32 : Option (Grid 12) := box12133_12_gram178_run32Rows.map Grid.ofRows
private theorem box12133_12_gram178_run32_eq : (box12133_12_gram178_run0.bind (run row12133Orientation.signs 32 0x80b440b3b062b2313240214021304210b38442b3607270a1403132402130421072b642b3a073a3b143b1b7a170a1ba51a041b231324021304210519842b35183a073a3b1403195805380324021304210539850983295b3849384)) = box12133_12_gram178_run32 := by decide +kernel

private def box12133_12_gram178_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram178_run32.bind (run row12133Orientation.signs 13 0x80b440b3b062b2313240214021304210b38442b3607270a14031))).map Grid.toRows)
private def box12133_12_gram178_run64 : Option (Grid 12) := box12133_12_gram178_run64Rows.map Grid.ofRows
private theorem box12133_12_gram178_run64_eq : (box12133_12_gram178_run32.bind (run row12133Orientation.signs 13 0x80b440b3b062b2313240214021304210b38442b3607270a14031)) = box12133_12_gram178_run64 := by decide +kernel

private theorem box12133_12_gram178_run : box12133_12_gram177_left.bind (run row12133Orientation.signs 77 0x80b440b3b062b2313240214021304210b38442b3607270a1403132402130421072b642b3a073a3b143b1b7a170a1ba51a041b231324021304210519842b35183a073a3b1403195805380324021304210539850983295b3849384908470b343b142a140319280213053983295b3849384908443b1b7a1ba71ba41b7314031b580958092805398b1985098b384938491849084b043438140818031) = box12133_12_gram178_run64 :=
  run_from_eq row12133Orientation.signs 32 45 0x80b440b3b062b2313240214021304210b38442b3607270a1403132402130421072b642b3a073a3b143b1b7a170a1ba51a041b231324021304210519842b35183a073a3b1403195805380324021304210539850983295b3849384908470b343b142a140319280213053983295b3849384908443b1b7a1ba71ba41b7314031b580958092805398b1985098b384938491849084b043438140818031 box12133_12_gram178_run0_eq (run_from_eq row12133Orientation.signs 32 13 0x80b440b3b062b2313240214021304210b38442b3607270a1403132402130421072b642b3a073a3b143b1b7a170a1ba51a041b231324021304210519842b35183a073a3b1403195805380324021304210539850983295b3849384 box12133_12_gram178_run32_eq (box12133_12_gram178_run64_eq))

def box12133_12_gram178 : Tree 12 := .close 77 0x80b440b3b062b2313240214021304210b38442b3607270a1403132402130421072b642b3a073a3b143b1b7a170a1ba51a041b231324021304210519842b35183a073a3b1403195805380324021304210539850983295b3849384908470b343b142a140319280213053983295b3849384908443b1b7a1ba71ba41b7314031b580958092805398b1985098b384938491849084b043438140818031
private theorem box12133_12_gram178_checked : box12133_12_gram178.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram177_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram178_run (by decide +kernel)

private def box12133_12_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram177_right.bind (run row12133Orientation.signs 29 0x40b8b0626032b2312130321021b3b04332402130421042b34031324021304210b38442b343b1215032404210b198519850989184908440838031))).map Grid.toRows)
private def box12133_12_gram179_run0 : Option (Grid 12) := box12133_12_gram179_run0Rows.map Grid.ofRows
private theorem box12133_12_gram179_run0_eq : (box12133_12_gram177_right.bind (run row12133Orientation.signs 29 0x40b8b0626032b2312130321021b3b04332402130421042b34031324021304210b38442b343b1215032404210b198519850989184908440838031)) = box12133_12_gram179_run0 := by decide +kernel

private theorem box12133_12_gram179_run : box12133_12_gram177_right.bind (run row12133Orientation.signs 29 0x40b8b0626032b2312130321021b3b04332402130421042b34031324021304210b38442b343b1215032404210b198519850989184908440838031) = box12133_12_gram179_run0 :=
  box12133_12_gram179_run0_eq

def box12133_12_gram179 : Tree 12 := .close 29 0x40b8b0626032b2312130321021b3b04332402130421042b34031324021304210b38442b343b1215032404210b198519850989184908440838031
private theorem box12133_12_gram179_checked : box12133_12_gram179.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram177_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram179_run (by decide +kernel)

def box12133_12_gram177 : Tree 12 := .split 2 0xba8442a1 1 8 (197469429152210) box12133_12_gram178 box12133_12_gram179
private theorem box12133_12_gram177_checked : box12133_12_gram177.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram176_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram177_run box12133_12_gram177_left_eq box12133_12_gram177_right_eq box12133_12_gram178_checked box12133_12_gram179_checked

private def box12133_12_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram176_right.bind (run row12133Orientation.signs 16 0xba85a8b4b1a4b04343b154b8ba85a8b4b1a4ba85a8b4ba85b580b043ba84a841))).map Grid.toRows)
private def box12133_12_gram180_run0 : Option (Grid 12) := box12133_12_gram180_run0Rows.map Grid.ofRows
private theorem box12133_12_gram180_run0_eq : (box12133_12_gram176_right.bind (run row12133Orientation.signs 16 0xba85a8b4b1a4b04343b154b8ba85a8b4b1a4ba85a8b4ba85b580b043ba84a841)) = box12133_12_gram180_run0 := by decide +kernel

private theorem box12133_12_gram180_run : box12133_12_gram176_right.bind (run row12133Orientation.signs 16 0xba85a8b4b1a4b04343b154b8ba85a8b4b1a4ba85a8b4ba85b580b043ba84a841) = box12133_12_gram180_run0 :=
  box12133_12_gram180_run0_eq

private def box12133_12_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram180_run0 0 0 1 8 (197469429152210) false).map Grid.toRows)
private def box12133_12_gram180_left : Option (Grid 12) := box12133_12_gram180_leftRows.map Grid.ofRows
private theorem box12133_12_gram180_left_eq : splitChild? row12133Orientation.signs box12133_12_gram180_run0 0 0 1 8 (197469429152210) false = box12133_12_gram180_left := by decide +kernel

private def box12133_12_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_12_gram180_run0 0 0 1 8 (197469429152210) true).map Grid.toRows)
private def box12133_12_gram180_right : Option (Grid 12) := box12133_12_gram180_rightRows.map Grid.ofRows
private theorem box12133_12_gram180_right_eq : splitChild? row12133Orientation.signs box12133_12_gram180_run0 0 0 1 8 (197469429152210) true = box12133_12_gram180_right := by decide +kernel

private def box12133_12_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram180_left.bind (run row12133Orientation.signs 32 0xb0626032b2312130321021b3b0432130321021b772b6b2312130321021b772b6b7a6b7a1b2712130a6b772b6b7a63295ba85a8b443b1b7a1b2a1ba41958092805398b1985098a6b7b7a6ba85ba849384918490844081a84180314031))).map Grid.toRows)
private def box12133_12_gram181_run0 : Option (Grid 12) := box12133_12_gram181_run0Rows.map Grid.ofRows
private theorem box12133_12_gram181_run0_eq : (box12133_12_gram180_left.bind (run row12133Orientation.signs 32 0xb0626032b2312130321021b3b0432130321021b772b6b2312130321021b772b6b7a6b7a1b2712130a6b772b6b7a63295ba85a8b443b1b7a1b2a1ba41958092805398b1985098a6b7b7a6ba85ba849384918490844081a84180314031)) = box12133_12_gram181_run0 := by decide +kernel

private def box12133_12_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram181_run0.bind (run row12133Orientation.signs 14 0xb0626032b2312130321021b3b0432130321021b772b6b23121303210))).map Grid.toRows)
private def box12133_12_gram181_run32 : Option (Grid 12) := box12133_12_gram181_run32Rows.map Grid.ofRows
private theorem box12133_12_gram181_run32_eq : (box12133_12_gram181_run0.bind (run row12133Orientation.signs 14 0xb0626032b2312130321021b3b0432130321021b772b6b23121303210)) = box12133_12_gram181_run32 := by decide +kernel

private theorem box12133_12_gram181_run : box12133_12_gram180_left.bind (run row12133Orientation.signs 46 0xb0626032b2312130321021b3b0432130321021b772b6b2312130321021b772b6b7a6b7a1b2712130a6b772b6b7a63295ba85a8b443b1b7a1b2a1ba41958092805398b1985098a6b7b7a6ba85ba849384918490844081a84180314031) = box12133_12_gram181_run32 :=
  run_from_eq row12133Orientation.signs 32 14 0xb0626032b2312130321021b3b0432130321021b772b6b2312130321021b772b6b7a6b7a1b2712130a6b772b6b7a63295ba85a8b443b1b7a1b2a1ba41958092805398b1985098a6b7b7a6ba85ba849384918490844081a84180314031 box12133_12_gram181_run0_eq (box12133_12_gram181_run32_eq)

def box12133_12_gram181 : Tree 12 := .close 46 0xb0626032b2312130321021b3b0432130321021b772b6b2312130321021b772b6b7a6b7a1b2712130a6b772b6b7a63295ba85a8b443b1b7a1b2a1ba41958092805398b1985098a6b7b7a6ba85ba849384918490844081a84180314031
private theorem box12133_12_gram181_checked : box12133_12_gram181.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram180_left = true :=
  Tree.checkToFrom_close_eq box12133_12_gram181_run (by decide +kernel)

private def box12133_12_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram180_right.bind (run row12133Orientation.signs 32 0x10b4b1a440b3b062ba51b2314031324021304210321060a9a6b721b772b6b7a6a0b4b1a451a4b384908442b3b05243b1b7a1b5a1ba41b2314031a950425032402130421096ba54b8b5985198a6b7b7a6ba859085a8b4b1a451a4b38443b1b7a142a1a951ba41a941a0414031958021503240421054b8b19851985098a6b7ba85a8b451a4ba84b38491849084408343b142a1a84180314031b580))).map Grid.toRows)
private def box12133_12_gram182_run0 : Option (Grid 12) := box12133_12_gram182_run0Rows.map Grid.ofRows
private theorem box12133_12_gram182_run0_eq : (box12133_12_gram180_right.bind (run row12133Orientation.signs 32 0x10b4b1a440b3b062ba51b2314031324021304210321060a9a6b721b772b6b7a6a0b4b1a451a4b384908442b3b05243b1b7a1b5a1ba41b2314031a950425032402130421096ba54b8b5985198a6b7b7a6ba859085a8b4b1a451a4b38443b1b7a142a1a951ba41a941a0414031958021503240421054b8b19851985098a6b7ba85a8b451a4ba84b38491849084408343b142a1a84180314031b580)) = box12133_12_gram182_run0 := by decide +kernel

private def box12133_12_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram182_run0.bind (run row12133Orientation.signs 32 0x10b4b1a440b3b062ba51b2314031324021304210321060a9a6b721b772b6b7a6a0b4b1a451a4b384908442b3b05243b1b7a1b5a1ba41b2314031a950425032402130421096ba54b8b5985198a6b7b7a6ba859085a8b4b1a451a4))).map Grid.toRows)
private def box12133_12_gram182_run32 : Option (Grid 12) := box12133_12_gram182_run32Rows.map Grid.ofRows
private theorem box12133_12_gram182_run32_eq : (box12133_12_gram182_run0.bind (run row12133Orientation.signs 32 0x10b4b1a440b3b062ba51b2314031324021304210321060a9a6b721b772b6b7a6a0b4b1a451a4b384908442b3b05243b1b7a1b5a1ba41b2314031a950425032402130421096ba54b8b5985198a6b7b7a6ba859085a8b4b1a451a4)) = box12133_12_gram182_run32 := by decide +kernel

private def box12133_12_gram182_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_12_gram182_run32.bind (run row12133Orientation.signs 13 0x10b4b1a440b3b062ba51b2314031324021304210321060a9a6b7))).map Grid.toRows)
private def box12133_12_gram182_run64 : Option (Grid 12) := box12133_12_gram182_run64Rows.map Grid.ofRows
private theorem box12133_12_gram182_run64_eq : (box12133_12_gram182_run32.bind (run row12133Orientation.signs 13 0x10b4b1a440b3b062ba51b2314031324021304210321060a9a6b7)) = box12133_12_gram182_run64 := by decide +kernel

private theorem box12133_12_gram182_run : box12133_12_gram180_right.bind (run row12133Orientation.signs 77 0x10b4b1a440b3b062ba51b2314031324021304210321060a9a6b721b772b6b7a6a0b4b1a451a4b384908442b3b05243b1b7a1b5a1ba41b2314031a950425032402130421096ba54b8b5985198a6b7b7a6ba859085a8b4b1a451a4b38443b1b7a142a1a951ba41a941a0414031958021503240421054b8b19851985098a6b7ba85a8b451a4ba84b38491849084408343b142a1a84180314031b580) = box12133_12_gram182_run64 :=
  run_from_eq row12133Orientation.signs 32 45 0x10b4b1a440b3b062ba51b2314031324021304210321060a9a6b721b772b6b7a6a0b4b1a451a4b384908442b3b05243b1b7a1b5a1ba41b2314031a950425032402130421096ba54b8b5985198a6b7b7a6ba859085a8b4b1a451a4b38443b1b7a142a1a951ba41a941a0414031958021503240421054b8b19851985098a6b7ba85a8b451a4ba84b38491849084408343b142a1a84180314031b580 box12133_12_gram182_run0_eq (run_from_eq row12133Orientation.signs 32 13 0x10b4b1a440b3b062ba51b2314031324021304210321060a9a6b721b772b6b7a6a0b4b1a451a4b384908442b3b05243b1b7a1b5a1ba41b2314031a950425032402130421096ba54b8b5985198a6b7b7a6ba859085a8b4b1a451a4 box12133_12_gram182_run32_eq (box12133_12_gram182_run64_eq))

def box12133_12_gram182 : Tree 12 := .close 77 0x10b4b1a440b3b062ba51b2314031324021304210321060a9a6b721b772b6b7a6a0b4b1a451a4b384908442b3b05243b1b7a1b5a1ba41b2314031a950425032402130421096ba54b8b5985198a6b7b7a6ba859085a8b4b1a451a4b38443b1b7a142a1a951ba41a941a0414031958021503240421054b8b19851985098a6b7ba85a8b451a4ba84b38491849084408343b142a1a84180314031b580
private theorem box12133_12_gram182_checked : box12133_12_gram182.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram180_right = true :=
  Tree.checkToFrom_close_eq box12133_12_gram182_run (by decide +kernel)

def box12133_12_gram180 : Tree 12 := .split 16 0xba85a8b4b1a4b04343b154b8ba85a8b4b1a4ba85a8b4ba85b580b043ba84a841 1 8 (197469429152210) box12133_12_gram181 box12133_12_gram182
private theorem box12133_12_gram180_checked : box12133_12_gram180.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram176_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram180_run box12133_12_gram180_left_eq box12133_12_gram180_right_eq box12133_12_gram181_checked box12133_12_gram182_checked

def box12133_12_gram176 : Tree 12 := .split 7 0x4031b38443b1b384b498b1989184 1 10 (37963310762219) box12133_12_gram177 box12133_12_gram180
private theorem box12133_12_gram176_checked : box12133_12_gram176.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram174_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram176_run box12133_12_gram176_left_eq box12133_12_gram176_right_eq box12133_12_gram177_checked box12133_12_gram180_checked

def box12133_12_gram174 : Tree 12 := .split 6 0x904140319184438140818031 4 8 (85097288836062) box12133_12_gram175 box12133_12_gram176
private theorem box12133_12_gram174_checked : box12133_12_gram174.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram160_right = true :=
  Tree.checkToFrom_split_eq box12133_12_gram174_run box12133_12_gram174_left_eq box12133_12_gram174_right_eq box12133_12_gram175_checked box12133_12_gram176_checked

def box12133_12_gram160 : Tree 12 := .split 2 0x74a142a1 1 8 (186348308375781) box12133_12_gram161 box12133_12_gram174
theorem box12133_12_gram160_checked : box12133_12_gram160.checkToFrom row12133Orientation.signs (fun _ => false) box12133_12_gram159_left = true :=
  Tree.checkToFrom_split_eq box12133_12_gram160_run box12133_12_gram160_left_eq box12133_12_gram160_right_eq box12133_12_gram161_checked box12133_12_gram174_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
