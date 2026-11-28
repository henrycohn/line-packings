module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.Bounds

/-! # Gram checks for row 12133 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_13_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram163_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_13_gram164_run0 : Option (Grid 12) := box12133_13_gram164_run0Rows.map Grid.ofRows
private theorem box12133_13_gram164_run0_eq : (box12133_13_gram163_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_13_gram164_run0 := by decide +kernel

private theorem box12133_13_gram164_run : box12133_13_gram163_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_13_gram164_run0 :=
  box12133_13_gram164_run0_eq

private def box12133_13_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram164_run0 0 0 1 8 (186800457873884) false).map Grid.toRows)
private def box12133_13_gram164_left : Option (Grid 12) := box12133_13_gram164_leftRows.map Grid.ofRows
private theorem box12133_13_gram164_left_eq : splitChild? row12133Orientation.signs box12133_13_gram164_run0 0 0 1 8 (186800457873884) false = box12133_13_gram164_left := by decide +kernel

private def box12133_13_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram164_run0 0 0 1 8 (186800457873884) true).map Grid.toRows)
private def box12133_13_gram164_right : Option (Grid 12) := box12133_13_gram164_rightRows.map Grid.ofRows
private theorem box12133_13_gram164_right_eq : splitChild? row12133Orientation.signs box12133_13_gram164_run0 0 0 1 8 (186800457873884) true = box12133_13_gram164_right := by decide +kernel

private def box12133_13_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram164_left.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_13_gram165_run0 : Option (Grid 12) := box12133_13_gram165_run0Rows.map Grid.ofRows
private theorem box12133_13_gram165_run0_eq : (box12133_13_gram164_left.bind (run row12133Orientation.signs 1 0x8031)) = box12133_13_gram165_run0 := by decide +kernel

private theorem box12133_13_gram165_run : box12133_13_gram164_left.bind (run row12133Orientation.signs 1 0x8031) = box12133_13_gram165_run0 :=
  box12133_13_gram165_run0_eq

private def box12133_13_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram165_run0 0 0 4 8 (85906717444540) false).map Grid.toRows)
private def box12133_13_gram165_left : Option (Grid 12) := box12133_13_gram165_leftRows.map Grid.ofRows
private theorem box12133_13_gram165_left_eq : splitChild? row12133Orientation.signs box12133_13_gram165_run0 0 0 4 8 (85906717444540) false = box12133_13_gram165_left := by decide +kernel

private def box12133_13_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram165_run0 0 0 4 8 (85906717444540) true).map Grid.toRows)
private def box12133_13_gram165_right : Option (Grid 12) := box12133_13_gram165_rightRows.map Grid.ofRows
private theorem box12133_13_gram165_right_eq : splitChild? row12133Orientation.signs box12133_13_gram165_run0 0 0 4 8 (85906717444540) true = box12133_13_gram165_right := by decide +kernel

private def box12133_13_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram165_left.bind (run row12133Orientation.signs 20 0x54b85183b5805398b04343b190314031b384938443b1b38443b1b184b498b198ba84b38491844381))).map Grid.toRows)
private def box12133_13_gram166_run0 : Option (Grid 12) := box12133_13_gram166_run0Rows.map Grid.ofRows
private theorem box12133_13_gram166_run0_eq : (box12133_13_gram165_left.bind (run row12133Orientation.signs 20 0x54b85183b5805398b04343b190314031b384938443b1b38443b1b184b498b198ba84b38491844381)) = box12133_13_gram166_run0 := by decide +kernel

private theorem box12133_13_gram166_run : box12133_13_gram165_left.bind (run row12133Orientation.signs 20 0x54b85183b5805398b04343b190314031b384938443b1b38443b1b184b498b198ba84b38491844381) = box12133_13_gram166_run0 :=
  box12133_13_gram166_run0_eq

private def box12133_13_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram166_run0 0 0 1 10 (39012147960655) false).map Grid.toRows)
private def box12133_13_gram166_left : Option (Grid 12) := box12133_13_gram166_leftRows.map Grid.ofRows
private theorem box12133_13_gram166_left_eq : splitChild? row12133Orientation.signs box12133_13_gram166_run0 0 0 1 10 (39012147960655) false = box12133_13_gram166_left := by decide +kernel

private def box12133_13_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram166_run0 0 0 1 10 (39012147960655) true).map Grid.toRows)
private def box12133_13_gram166_right : Option (Grid 12) := box12133_13_gram166_rightRows.map Grid.ofRows
private theorem box12133_13_gram166_right_eq : splitChild? row12133Orientation.signs box12133_13_gram166_run0 0 0 1 10 (39012147960655) true = box12133_13_gram166_right := by decide +kernel

private def box12133_13_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram166_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_13_gram167_run0 : Option (Grid 12) := box12133_13_gram167_run0Rows.map Grid.ofRows
private theorem box12133_13_gram167_run0_eq : (box12133_13_gram166_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_13_gram167_run0 := by decide +kernel

private theorem box12133_13_gram167_run : box12133_13_gram166_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_13_gram167_run0 :=
  box12133_13_gram167_run0_eq

private def box12133_13_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram167_run0 0 0 1 8 (175720693893040) false).map Grid.toRows)
private def box12133_13_gram167_left : Option (Grid 12) := box12133_13_gram167_leftRows.map Grid.ofRows
private theorem box12133_13_gram167_left_eq : splitChild? row12133Orientation.signs box12133_13_gram167_run0 0 0 1 8 (175720693893040) false = box12133_13_gram167_left := by decide +kernel

private def box12133_13_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram167_run0 0 0 1 8 (175720693893040) true).map Grid.toRows)
private def box12133_13_gram167_right : Option (Grid 12) := box12133_13_gram167_rightRows.map Grid.ofRows
private theorem box12133_13_gram167_right_eq : splitChild? row12133Orientation.signs box12133_13_gram167_run0 0 0 1 8 (175720693893040) true = box12133_13_gram167_right := by decide +kernel

private def box12133_13_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram167_left.bind (run row12133Orientation.signs 21 0x40b8b0767083607287a1a87172b670b387b1b7a1ba71ba41b731b23132404210b19891844081a8418031))).map Grid.toRows)
private def box12133_13_gram168_run0 : Option (Grid 12) := box12133_13_gram168_run0Rows.map Grid.ofRows
private theorem box12133_13_gram168_run0_eq : (box12133_13_gram167_left.bind (run row12133Orientation.signs 21 0x40b8b0767083607287a1a87172b670b387b1b7a1ba71ba41b731b23132404210b19891844081a8418031)) = box12133_13_gram168_run0 := by decide +kernel

private theorem box12133_13_gram168_run : box12133_13_gram167_left.bind (run row12133Orientation.signs 21 0x40b8b0767083607287a1a87172b670b387b1b7a1ba71ba41b731b23132404210b19891844081a8418031) = box12133_13_gram168_run0 :=
  box12133_13_gram168_run0_eq

def box12133_13_gram168 : Tree 12 := .close 21 0x40b8b0767083607287a1a87172b670b387b1b7a1ba71ba41b731b23132404210b19891844081a8418031
private theorem box12133_13_gram168_checked : box12133_13_gram168.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram167_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram168_run (by decide +kernel)

private def box12133_13_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram167_right.bind (run row12133Orientation.signs 26 0xb0626032b2312130321021b3b043324021402130b38442b33240421042b3213032404210403143b1b198b3849184438140818031))).map Grid.toRows)
private def box12133_13_gram169_run0 : Option (Grid 12) := box12133_13_gram169_run0Rows.map Grid.ofRows
private theorem box12133_13_gram169_run0_eq : (box12133_13_gram167_right.bind (run row12133Orientation.signs 26 0xb0626032b2312130321021b3b043324021402130b38442b33240421042b3213032404210403143b1b198b3849184438140818031)) = box12133_13_gram169_run0 := by decide +kernel

private theorem box12133_13_gram169_run : box12133_13_gram167_right.bind (run row12133Orientation.signs 26 0xb0626032b2312130321021b3b043324021402130b38442b33240421042b3213032404210403143b1b198b3849184438140818031) = box12133_13_gram169_run0 :=
  box12133_13_gram169_run0_eq

def box12133_13_gram169 : Tree 12 := .close 26 0xb0626032b2312130321021b3b043324021402130b38442b33240421042b3213032404210403143b1b198b3849184438140818031
private theorem box12133_13_gram169_checked : box12133_13_gram169.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram167_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram169_run (by decide +kernel)

def box12133_13_gram167 : Tree 12 := .split 1 0x42a1 1 8 (175720693893040) box12133_13_gram168 box12133_13_gram169
private theorem box12133_13_gram167_checked : box12133_13_gram167.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram166_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram167_run box12133_13_gram167_left_eq box12133_13_gram167_right_eq box12133_13_gram168_checked box12133_13_gram169_checked

private def box12133_13_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram166_right.bind (run row12133Orientation.signs 2 0x51a442a1))).map Grid.toRows)
private def box12133_13_gram170_run0 : Option (Grid 12) := box12133_13_gram170_run0Rows.map Grid.ofRows
private theorem box12133_13_gram170_run0_eq : (box12133_13_gram166_right.bind (run row12133Orientation.signs 2 0x51a442a1)) = box12133_13_gram170_run0 := by decide +kernel

private theorem box12133_13_gram170_run : box12133_13_gram166_right.bind (run row12133Orientation.signs 2 0x51a442a1) = box12133_13_gram170_run0 :=
  box12133_13_gram170_run0_eq

private def box12133_13_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram170_run0 0 0 1 8 (175720693893040) false).map Grid.toRows)
private def box12133_13_gram170_left : Option (Grid 12) := box12133_13_gram170_leftRows.map Grid.ofRows
private theorem box12133_13_gram170_left_eq : splitChild? row12133Orientation.signs box12133_13_gram170_run0 0 0 1 8 (175720693893040) false = box12133_13_gram170_left := by decide +kernel

private def box12133_13_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram170_run0 0 0 1 8 (175720693893040) true).map Grid.toRows)
private def box12133_13_gram170_right : Option (Grid 12) := box12133_13_gram170_rightRows.map Grid.ofRows
private theorem box12133_13_gram170_right_eq : splitChild? row12133Orientation.signs box12133_13_gram170_run0 0 0 1 8 (175720693893040) true = box12133_13_gram170_right := by decide +kernel

private def box12133_13_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram170_left.bind (run row12133Orientation.signs 32 0x60b26072b2a1a271ba51a25121402130321072b621a551a442b370b3a2b1b7a1b2312130321054b821b772b6ba855183b243b7a1b5a1ba41b7315380324042105398b1985098ba85ba84b38493849184b084908443814081a8418031))).map Grid.toRows)
private def box12133_13_gram171_run0 : Option (Grid 12) := box12133_13_gram171_run0Rows.map Grid.ofRows
private theorem box12133_13_gram171_run0_eq : (box12133_13_gram170_left.bind (run row12133Orientation.signs 32 0x60b26072b2a1a271ba51a25121402130321072b621a551a442b370b3a2b1b7a1b2312130321054b821b772b6ba855183b243b7a1b5a1ba41b7315380324042105398b1985098ba85ba84b38493849184b084908443814081a8418031)) = box12133_13_gram171_run0 := by decide +kernel

private def box12133_13_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram171_run0.bind (run row12133Orientation.signs 14 0x60b26072b2a1a271ba51a25121402130321072b621a551a442b370b3))).map Grid.toRows)
private def box12133_13_gram171_run32 : Option (Grid 12) := box12133_13_gram171_run32Rows.map Grid.ofRows
private theorem box12133_13_gram171_run32_eq : (box12133_13_gram171_run0.bind (run row12133Orientation.signs 14 0x60b26072b2a1a271ba51a25121402130321072b621a551a442b370b3)) = box12133_13_gram171_run32 := by decide +kernel

private theorem box12133_13_gram171_run : box12133_13_gram170_left.bind (run row12133Orientation.signs 46 0x60b26072b2a1a271ba51a25121402130321072b621a551a442b370b3a2b1b7a1b2312130321054b821b772b6ba855183b243b7a1b5a1ba41b7315380324042105398b1985098ba85ba84b38493849184b084908443814081a8418031) = box12133_13_gram171_run32 :=
  run_from_eq row12133Orientation.signs 32 14 0x60b26072b2a1a271ba51a25121402130321072b621a551a442b370b3a2b1b7a1b2312130321054b821b772b6ba855183b243b7a1b5a1ba41b7315380324042105398b1985098ba85ba84b38493849184b084908443814081a8418031 box12133_13_gram171_run0_eq (box12133_13_gram171_run32_eq)

def box12133_13_gram171 : Tree 12 := .close 46 0x60b26072b2a1a271ba51a25121402130321072b621a551a442b370b3a2b1b7a1b2312130321054b821b772b6ba855183b243b7a1b5a1ba41b7315380324042105398b1985098ba85ba84b38493849184b084908443814081a8418031
private theorem box12133_13_gram171_checked : box12133_13_gram171.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram170_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram171_run (by decide +kernel)

private def box12133_13_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram170_right.bind (run row12133Orientation.signs 32 0x715275a12130321021ba72b651a4b7a1b2a1a271ba51a2512130321054b821b772b6b7a651a45183b7a1b5a1b2a1a251538054b853985098a6b7b7a6ba8551a49384908443b1b7a1b5a154b85183b5a1ba4140315398b198ba85ba84b384938491844381a8418031))).map Grid.toRows)
private def box12133_13_gram172_run0 : Option (Grid 12) := box12133_13_gram172_run0Rows.map Grid.ofRows
private theorem box12133_13_gram172_run0_eq : (box12133_13_gram170_right.bind (run row12133Orientation.signs 32 0x715275a12130321021ba72b651a4b7a1b2a1a271ba51a2512130321054b821b772b6b7a651a45183b7a1b5a1b2a1a251538054b853985098a6b7b7a6ba8551a49384908443b1b7a1b5a154b85183b5a1ba4140315398b198ba85ba84b384938491844381a8418031)) = box12133_13_gram172_run0 := by decide +kernel

private def box12133_13_gram172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram172_run0.bind (run row12133Orientation.signs 20 0x715275a12130321021ba72b651a4b7a1b2a1a271ba51a2512130321054b821b772b6b7a651a45183))).map Grid.toRows)
private def box12133_13_gram172_run32 : Option (Grid 12) := box12133_13_gram172_run32Rows.map Grid.ofRows
private theorem box12133_13_gram172_run32_eq : (box12133_13_gram172_run0.bind (run row12133Orientation.signs 20 0x715275a12130321021ba72b651a4b7a1b2a1a271ba51a2512130321054b821b772b6b7a651a45183)) = box12133_13_gram172_run32 := by decide +kernel

private theorem box12133_13_gram172_run : box12133_13_gram170_right.bind (run row12133Orientation.signs 52 0x715275a12130321021ba72b651a4b7a1b2a1a271ba51a2512130321054b821b772b6b7a651a45183b7a1b5a1b2a1a251538054b853985098a6b7b7a6ba8551a49384908443b1b7a1b5a154b85183b5a1ba4140315398b198ba85ba84b384938491844381a8418031) = box12133_13_gram172_run32 :=
  run_from_eq row12133Orientation.signs 32 20 0x715275a12130321021ba72b651a4b7a1b2a1a271ba51a2512130321054b821b772b6b7a651a45183b7a1b5a1b2a1a251538054b853985098a6b7b7a6ba8551a49384908443b1b7a1b5a154b85183b5a1ba4140315398b198ba85ba84b384938491844381a8418031 box12133_13_gram172_run0_eq (box12133_13_gram172_run32_eq)

def box12133_13_gram172 : Tree 12 := .close 52 0x715275a12130321021ba72b651a4b7a1b2a1a271ba51a2512130321054b821b772b6b7a651a45183b7a1b5a1b2a1a251538054b853985098a6b7b7a6ba8551a49384908443b1b7a1b5a154b85183b5a1ba4140315398b198ba85ba84b384938491844381a8418031
private theorem box12133_13_gram172_checked : box12133_13_gram172.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram170_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram172_run (by decide +kernel)

def box12133_13_gram170 : Tree 12 := .split 2 0x51a442a1 1 8 (175720693893040) box12133_13_gram171 box12133_13_gram172
private theorem box12133_13_gram170_checked : box12133_13_gram170.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram166_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram170_run box12133_13_gram170_left_eq box12133_13_gram170_right_eq box12133_13_gram171_checked box12133_13_gram172_checked

def box12133_13_gram166 : Tree 12 := .split 20 0x54b85183b5805398b04343b190314031b384938443b1b38443b1b184b498b198ba84b38491844381 1 10 (39012147960655) box12133_13_gram167 box12133_13_gram170
private theorem box12133_13_gram166_checked : box12133_13_gram166.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram165_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram166_run box12133_13_gram166_left_eq box12133_13_gram166_right_eq box12133_13_gram167_checked box12133_13_gram170_checked

private def box12133_13_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram165_right.bind (run row12133Orientation.signs 16 0xb384518343b1b38474b1ba71b7319031b4985398b198ba849384918443814081))).map Grid.toRows)
private def box12133_13_gram173_run0 : Option (Grid 12) := box12133_13_gram173_run0Rows.map Grid.ofRows
private theorem box12133_13_gram173_run0_eq : (box12133_13_gram165_right.bind (run row12133Orientation.signs 16 0xb384518343b1b38474b1ba71b7319031b4985398b198ba849384918443814081)) = box12133_13_gram173_run0 := by decide +kernel

private theorem box12133_13_gram173_run : box12133_13_gram165_right.bind (run row12133Orientation.signs 16 0xb384518343b1b38474b1ba71b7319031b4985398b198ba849384918443814081) = box12133_13_gram173_run0 :=
  box12133_13_gram173_run0_eq

private def box12133_13_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram173_run0 0 0 1 10 (39012147960655) false).map Grid.toRows)
private def box12133_13_gram173_left : Option (Grid 12) := box12133_13_gram173_leftRows.map Grid.ofRows
private theorem box12133_13_gram173_left_eq : splitChild? row12133Orientation.signs box12133_13_gram173_run0 0 0 1 10 (39012147960655) false = box12133_13_gram173_left := by decide +kernel

private def box12133_13_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram173_run0 0 0 1 10 (39012147960655) true).map Grid.toRows)
private def box12133_13_gram173_right : Option (Grid 12) := box12133_13_gram173_rightRows.map Grid.ofRows
private theorem box12133_13_gram173_right_eq : splitChild? row12133Orientation.signs box12133_13_gram173_run0 0 0 1 10 (39012147960655) true = box12133_13_gram173_right := by decide +kernel

private def box12133_13_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram173_left.bind (run row12133Orientation.signs 32 0xb062b231213032102175b0845172607275a140a12130321021b7518772b6b7a6a07375a1b271a6b721b7518772b6b7a6a3b4a3b1b7a175a1b271a6b7518772b6b7a6ba85ba84b7a175a1b2a1a871a2105187a087ba85708387a1a871a6b787b4b7a1b5a175a174a1ba71ba41a841a041))).map Grid.toRows)
private def box12133_13_gram174_run0 : Option (Grid 12) := box12133_13_gram174_run0Rows.map Grid.ofRows
private theorem box12133_13_gram174_run0_eq : (box12133_13_gram173_left.bind (run row12133Orientation.signs 32 0xb062b231213032102175b0845172607275a140a12130321021b7518772b6b7a6a07375a1b271a6b721b7518772b6b7a6a3b4a3b1b7a175a1b271a6b7518772b6b7a6ba85ba84b7a175a1b2a1a871a2105187a087ba85708387a1a871a6b787b4b7a1b5a175a174a1ba71ba41a841a041)) = box12133_13_gram174_run0 := by decide +kernel

private def box12133_13_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram174_run0.bind (run row12133Orientation.signs 24 0xb062b231213032102175b0845172607275a140a12130321021b7518772b6b7a6a07375a1b271a6b721b7518772b6b7a6))).map Grid.toRows)
private def box12133_13_gram174_run32 : Option (Grid 12) := box12133_13_gram174_run32Rows.map Grid.ofRows
private theorem box12133_13_gram174_run32_eq : (box12133_13_gram174_run0.bind (run row12133Orientation.signs 24 0xb062b231213032102175b0845172607275a140a12130321021b7518772b6b7a6a07375a1b271a6b721b7518772b6b7a6)) = box12133_13_gram174_run32 := by decide +kernel

private theorem box12133_13_gram174_run : box12133_13_gram173_left.bind (run row12133Orientation.signs 56 0xb062b231213032102175b0845172607275a140a12130321021b7518772b6b7a6a07375a1b271a6b721b7518772b6b7a6a3b4a3b1b7a175a1b271a6b7518772b6b7a6ba85ba84b7a175a1b2a1a871a2105187a087ba85708387a1a871a6b787b4b7a1b5a175a174a1ba71ba41a841a041) = box12133_13_gram174_run32 :=
  run_from_eq row12133Orientation.signs 32 24 0xb062b231213032102175b0845172607275a140a12130321021b7518772b6b7a6a07375a1b271a6b721b7518772b6b7a6a3b4a3b1b7a175a1b271a6b7518772b6b7a6ba85ba84b7a175a1b2a1a871a2105187a087ba85708387a1a871a6b787b4b7a1b5a175a174a1ba71ba41a841a041 box12133_13_gram174_run0_eq (box12133_13_gram174_run32_eq)

def box12133_13_gram174 : Tree 12 := .close 56 0xb062b231213032102175b0845172607275a140a12130321021b7518772b6b7a6a07375a1b271a6b721b7518772b6b7a6a3b4a3b1b7a175a1b271a6b7518772b6b7a6ba85ba84b7a175a1b2a1a871a2105187a087ba85708387a1a871a6b787b4b7a1b5a175a174a1ba71ba41a841a041
private theorem box12133_13_gram174_checked : box12133_13_gram174.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram173_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram174_run (by decide +kernel)

private def box12133_13_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram173_right.bind (run row12133Orientation.signs 15 0x87b474b1b7a1b7a6ba85b5a1a6b7ba85b7a1b5a1ba85b5a174a1ba41a841))).map Grid.toRows)
private def box12133_13_gram175_run0 : Option (Grid 12) := box12133_13_gram175_run0Rows.map Grid.ofRows
private theorem box12133_13_gram175_run0_eq : (box12133_13_gram173_right.bind (run row12133Orientation.signs 15 0x87b474b1b7a1b7a6ba85b5a1a6b7ba85b7a1b5a1ba85b5a174a1ba41a841)) = box12133_13_gram175_run0 := by decide +kernel

private theorem box12133_13_gram175_run : box12133_13_gram173_right.bind (run row12133Orientation.signs 15 0x87b474b1b7a1b7a6ba85b5a1a6b7ba85b7a1b5a1ba85b5a174a1ba41a841) = box12133_13_gram175_run0 :=
  box12133_13_gram175_run0_eq

private def box12133_13_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram175_run0 0 0 1 8 (175720693893040) false).map Grid.toRows)
private def box12133_13_gram175_left : Option (Grid 12) := box12133_13_gram175_leftRows.map Grid.ofRows
private theorem box12133_13_gram175_left_eq : splitChild? row12133Orientation.signs box12133_13_gram175_run0 0 0 1 8 (175720693893040) false = box12133_13_gram175_left := by decide +kernel

private def box12133_13_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram175_run0 0 0 1 8 (175720693893040) true).map Grid.toRows)
private def box12133_13_gram175_right : Option (Grid 12) := box12133_13_gram175_rightRows.map Grid.ofRows
private theorem box12133_13_gram175_right_eq : splitChild? row12133Orientation.signs box12133_13_gram175_run0 0 0 1 8 (175720693893040) true = box12133_13_gram175_right := by decide +kernel

private def box12133_13_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram175_left.bind (run row12133Orientation.signs 17 0x40b8b07660b3b7a1ba515180b19850989184b08490845183708387a14081a8418031))).map Grid.toRows)
private def box12133_13_gram176_run0 : Option (Grid 12) := box12133_13_gram176_run0Rows.map Grid.ofRows
private theorem box12133_13_gram176_run0_eq : (box12133_13_gram175_left.bind (run row12133Orientation.signs 17 0x40b8b07660b3b7a1ba515180b19850989184b08490845183708387a14081a8418031)) = box12133_13_gram176_run0 := by decide +kernel

private theorem box12133_13_gram176_run : box12133_13_gram175_left.bind (run row12133Orientation.signs 17 0x40b8b07660b3b7a1ba515180b19850989184b08490845183708387a14081a8418031) = box12133_13_gram176_run0 :=
  box12133_13_gram176_run0_eq

def box12133_13_gram176 : Tree 12 := .close 17 0x40b8b07660b3b7a1ba515180b19850989184b08490845183708387a14081a8418031
private theorem box12133_13_gram176_checked : box12133_13_gram176.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram175_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram176_run (by decide +kernel)

private def box12133_13_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram175_right.bind (run row12133Orientation.signs 32 0xb07670b3b04360b26072b062603243b172b1b231b7212130321021b772b6b7a6b7a1b271ba5121305198a6b772b6b7a670b35183b243b043b7a1ba4195805380324042105398b1985098ba85b38493849184908443814081a8418031))).map Grid.toRows)
private def box12133_13_gram177_run0 : Option (Grid 12) := box12133_13_gram177_run0Rows.map Grid.ofRows
private theorem box12133_13_gram177_run0_eq : (box12133_13_gram175_right.bind (run row12133Orientation.signs 32 0xb07670b3b04360b26072b062603243b172b1b231b7212130321021b772b6b7a6b7a1b271ba5121305198a6b772b6b7a670b35183b243b043b7a1ba4195805380324042105398b1985098ba85b38493849184908443814081a8418031)) = box12133_13_gram177_run0 := by decide +kernel

private def box12133_13_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram177_run0.bind (run row12133Orientation.signs 14 0xb07670b3b04360b26072b062603243b172b1b231b7212130321021b7))).map Grid.toRows)
private def box12133_13_gram177_run32 : Option (Grid 12) := box12133_13_gram177_run32Rows.map Grid.ofRows
private theorem box12133_13_gram177_run32_eq : (box12133_13_gram177_run0.bind (run row12133Orientation.signs 14 0xb07670b3b04360b26072b062603243b172b1b231b7212130321021b7)) = box12133_13_gram177_run32 := by decide +kernel

private theorem box12133_13_gram177_run : box12133_13_gram175_right.bind (run row12133Orientation.signs 46 0xb07670b3b04360b26072b062603243b172b1b231b7212130321021b772b6b7a6b7a1b271ba5121305198a6b772b6b7a670b35183b243b043b7a1ba4195805380324042105398b1985098ba85b38493849184908443814081a8418031) = box12133_13_gram177_run32 :=
  run_from_eq row12133Orientation.signs 32 14 0xb07670b3b04360b26072b062603243b172b1b231b7212130321021b772b6b7a6b7a1b271ba5121305198a6b772b6b7a670b35183b243b043b7a1ba4195805380324042105398b1985098ba85b38493849184908443814081a8418031 box12133_13_gram177_run0_eq (box12133_13_gram177_run32_eq)

def box12133_13_gram177 : Tree 12 := .close 46 0xb07670b3b04360b26072b062603243b172b1b231b7212130321021b772b6b7a6b7a1b271ba5121305198a6b772b6b7a670b35183b243b043b7a1ba4195805380324042105398b1985098ba85b38493849184908443814081a8418031
private theorem box12133_13_gram177_checked : box12133_13_gram177.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram175_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram177_run (by decide +kernel)

def box12133_13_gram175 : Tree 12 := .split 15 0x87b474b1b7a1b7a6ba85b5a1a6b7ba85b7a1b5a1ba85b5a174a1ba41a841 1 8 (175720693893040) box12133_13_gram176 box12133_13_gram177
private theorem box12133_13_gram175_checked : box12133_13_gram175.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram173_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram175_run box12133_13_gram175_left_eq box12133_13_gram175_right_eq box12133_13_gram176_checked box12133_13_gram177_checked

def box12133_13_gram173 : Tree 12 := .split 16 0xb384518343b1b38474b1ba71b7319031b4985398b198ba849384918443814081 1 10 (39012147960655) box12133_13_gram174 box12133_13_gram175
private theorem box12133_13_gram173_checked : box12133_13_gram173.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram165_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram173_run box12133_13_gram173_left_eq box12133_13_gram173_right_eq box12133_13_gram174_checked box12133_13_gram175_checked

def box12133_13_gram165 : Tree 12 := .split 1 0x8031 4 8 (85906717444540) box12133_13_gram166 box12133_13_gram173
private theorem box12133_13_gram165_checked : box12133_13_gram165.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram164_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram165_run box12133_13_gram165_left_eq box12133_13_gram165_right_eq box12133_13_gram166_checked box12133_13_gram173_checked

private def box12133_13_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram164_right.bind (run row12133Orientation.signs 9 0x43b190414031b198b3849184438140818031))).map Grid.toRows)
private def box12133_13_gram178_run0 : Option (Grid 12) := box12133_13_gram178_run0Rows.map Grid.ofRows
private theorem box12133_13_gram178_run0_eq : (box12133_13_gram164_right.bind (run row12133Orientation.signs 9 0x43b190414031b198b3849184438140818031)) = box12133_13_gram178_run0 := by decide +kernel

private theorem box12133_13_gram178_run : box12133_13_gram164_right.bind (run row12133Orientation.signs 9 0x43b190414031b198b3849184438140818031) = box12133_13_gram178_run0 :=
  box12133_13_gram178_run0_eq

private def box12133_13_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram178_run0 0 0 4 8 (85906717444540) false).map Grid.toRows)
private def box12133_13_gram178_left : Option (Grid 12) := box12133_13_gram178_leftRows.map Grid.ofRows
private theorem box12133_13_gram178_left_eq : splitChild? row12133Orientation.signs box12133_13_gram178_run0 0 0 4 8 (85906717444540) false = box12133_13_gram178_left := by decide +kernel

private def box12133_13_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram178_run0 0 0 4 8 (85906717444540) true).map Grid.toRows)
private def box12133_13_gram178_right : Option (Grid 12) := box12133_13_gram178_rightRows.map Grid.ofRows
private theorem box12133_13_gram178_right_eq : splitChild? row12133Orientation.signs box12133_13_gram178_run0 0 0 4 8 (85906717444540) true = box12133_13_gram178_right := by decide +kernel

private def box12133_13_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram178_left.bind (run row12133Orientation.signs 32 0xb0626032b2312130321021b3b04363b2b2312130321021b3324021304210b19842b34083b2438031403132404210b3844083814343b180314031b198b384814343b1b498b198b38491848143))).map Grid.toRows)
private def box12133_13_gram179_run0 : Option (Grid 12) := box12133_13_gram179_run0Rows.map Grid.ofRows
private theorem box12133_13_gram179_run0_eq : (box12133_13_gram178_left.bind (run row12133Orientation.signs 32 0xb0626032b2312130321021b3b04363b2b2312130321021b3324021304210b19842b34083b2438031403132404210b3844083814343b180314031b198b384814343b1b498b198b38491848143)) = box12133_13_gram179_run0 := by decide +kernel

private def box12133_13_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram179_run0.bind (run row12133Orientation.signs 6 0xb0626032b2312130321021b3))).map Grid.toRows)
private def box12133_13_gram179_run32 : Option (Grid 12) := box12133_13_gram179_run32Rows.map Grid.ofRows
private theorem box12133_13_gram179_run32_eq : (box12133_13_gram179_run0.bind (run row12133Orientation.signs 6 0xb0626032b2312130321021b3)) = box12133_13_gram179_run32 := by decide +kernel

private theorem box12133_13_gram179_run : box12133_13_gram178_left.bind (run row12133Orientation.signs 38 0xb0626032b2312130321021b3b04363b2b2312130321021b3324021304210b19842b34083b2438031403132404210b3844083814343b180314031b198b384814343b1b498b198b38491848143) = box12133_13_gram179_run32 :=
  run_from_eq row12133Orientation.signs 32 6 0xb0626032b2312130321021b3b04363b2b2312130321021b3324021304210b19842b34083b2438031403132404210b3844083814343b180314031b198b384814343b1b498b198b38491848143 box12133_13_gram179_run0_eq (box12133_13_gram179_run32_eq)

def box12133_13_gram179 : Tree 12 := .close 38 0xb0626032b2312130321021b3b04363b2b2312130321021b3324021304210b19842b34083b2438031403132404210b3844083814343b180314031b198b384814343b1b498b198b38491848143
private theorem box12133_13_gram179_checked : box12133_13_gram179.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram178_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram179_run (by decide +kernel)

private def box12133_13_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram178_right.bind (run row12133Orientation.signs 13 0x54b84031b580b04343b14031b384b18443b1b498b198b3849184))).map Grid.toRows)
private def box12133_13_gram180_run0 : Option (Grid 12) := box12133_13_gram180_run0Rows.map Grid.ofRows
private theorem box12133_13_gram180_run0_eq : (box12133_13_gram178_right.bind (run row12133Orientation.signs 13 0x54b84031b580b04343b14031b384b18443b1b498b198b3849184)) = box12133_13_gram180_run0 := by decide +kernel

private theorem box12133_13_gram180_run : box12133_13_gram178_right.bind (run row12133Orientation.signs 13 0x54b84031b580b04343b14031b384b18443b1b498b198b3849184) = box12133_13_gram180_run0 :=
  box12133_13_gram180_run0_eq

private def box12133_13_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram180_run0 0 0 1 10 (39012147960655) false).map Grid.toRows)
private def box12133_13_gram180_left : Option (Grid 12) := box12133_13_gram180_leftRows.map Grid.ofRows
private theorem box12133_13_gram180_left_eq : splitChild? row12133Orientation.signs box12133_13_gram180_run0 0 0 1 10 (39012147960655) false = box12133_13_gram180_left := by decide +kernel

private def box12133_13_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram180_run0 0 0 1 10 (39012147960655) true).map Grid.toRows)
private def box12133_13_gram180_right : Option (Grid 12) := box12133_13_gram180_rightRows.map Grid.ofRows
private theorem box12133_13_gram180_right_eq : splitChild? row12133Orientation.signs box12133_13_gram180_run0 0 0 1 10 (39012147960655) true = box12133_13_gram180_right := by decide +kernel

private def box12133_13_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram180_left.bind (run row12133Orientation.signs 1 0xba84))).map Grid.toRows)
private def box12133_13_gram181_run0 : Option (Grid 12) := box12133_13_gram181_run0Rows.map Grid.ofRows
private theorem box12133_13_gram181_run0_eq : (box12133_13_gram180_left.bind (run row12133Orientation.signs 1 0xba84)) = box12133_13_gram181_run0 := by decide +kernel

private theorem box12133_13_gram181_run : box12133_13_gram180_left.bind (run row12133Orientation.signs 1 0xba84) = box12133_13_gram181_run0 :=
  box12133_13_gram181_run0_eq

private def box12133_13_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram181_run0 0 0 1 8 (197880221854728) false).map Grid.toRows)
private def box12133_13_gram181_left : Option (Grid 12) := box12133_13_gram181_leftRows.map Grid.ofRows
private theorem box12133_13_gram181_left_eq : splitChild? row12133Orientation.signs box12133_13_gram181_run0 0 0 1 8 (197880221854728) false = box12133_13_gram181_left := by decide +kernel

private def box12133_13_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram181_run0 0 0 1 8 (197880221854728) true).map Grid.toRows)
private def box12133_13_gram181_right : Option (Grid 12) := box12133_13_gram181_rightRows.map Grid.ofRows
private theorem box12133_13_gram181_right_eq : splitChild? row12133Orientation.signs box12133_13_gram181_run0 0 0 1 8 (197880221854728) true = box12133_13_gram181_right := by decide +kernel

private def box12133_13_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram181_left.bind (run row12133Orientation.signs 32 0x40b880b4b08440b3b062b231324021402130421042b3607270a132402130421072b642b3a073a3b1b7a170a1ba51a041b2313240213042105198a3b4b38442b35183a073ba5140319580538032402130421053985198509893849084518343b142a1403195805380324021304210539850983295b3849384908470b3a3b143b1b7a142a14031958092802130539850983295b3849384908443b1ba71ba41b7314031958092805398b1985098b384938491849084438140818031))).map Grid.toRows)
private def box12133_13_gram182_run0 : Option (Grid 12) := box12133_13_gram182_run0Rows.map Grid.ofRows
private theorem box12133_13_gram182_run0_eq : (box12133_13_gram181_left.bind (run row12133Orientation.signs 32 0x40b880b4b08440b3b062b231324021402130421042b3607270a132402130421072b642b3a073a3b1b7a170a1ba51a041b2313240213042105198a3b4b38442b35183a073ba5140319580538032402130421053985198509893849084518343b142a1403195805380324021304210539850983295b3849384908470b3a3b143b1b7a142a14031958092802130539850983295b3849384908443b1ba71ba41b7314031958092805398b1985098b384938491849084438140818031)) = box12133_13_gram182_run0 := by decide +kernel

private def box12133_13_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram182_run0.bind (run row12133Orientation.signs 32 0x40b880b4b08440b3b062b231324021402130421042b3607270a132402130421072b642b3a073a3b1b7a170a1ba51a041b2313240213042105198a3b4b38442b35183a073ba5140319580538032402130421053985198509893849084518343b142a1403195805380324021304210539850983295b38493849084))).map Grid.toRows)
private def box12133_13_gram182_run32 : Option (Grid 12) := box12133_13_gram182_run32Rows.map Grid.ofRows
private theorem box12133_13_gram182_run32_eq : (box12133_13_gram182_run0.bind (run row12133Orientation.signs 32 0x40b880b4b08440b3b062b231324021402130421042b3607270a132402130421072b642b3a073a3b1b7a170a1ba51a041b2313240213042105198a3b4b38442b35183a073ba5140319580538032402130421053985198509893849084518343b142a1403195805380324021304210539850983295b38493849084)) = box12133_13_gram182_run32 := by decide +kernel

private def box12133_13_gram182_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram182_run32.bind (run row12133Orientation.signs 29 0x40b880b4b08440b3b062b231324021402130421042b3607270a132402130421072b642b3a073a3b1b7a170a1ba51a041b2313240213042105198))).map Grid.toRows)
private def box12133_13_gram182_run64 : Option (Grid 12) := box12133_13_gram182_run64Rows.map Grid.ofRows
private theorem box12133_13_gram182_run64_eq : (box12133_13_gram182_run32.bind (run row12133Orientation.signs 29 0x40b880b4b08440b3b062b231324021402130421042b3607270a132402130421072b642b3a073a3b1b7a170a1ba51a041b2313240213042105198)) = box12133_13_gram182_run64 := by decide +kernel

private theorem box12133_13_gram182_run : box12133_13_gram181_left.bind (run row12133Orientation.signs 93 0x40b880b4b08440b3b062b231324021402130421042b3607270a132402130421072b642b3a073a3b1b7a170a1ba51a041b2313240213042105198a3b4b38442b35183a073ba5140319580538032402130421053985198509893849084518343b142a1403195805380324021304210539850983295b3849384908470b3a3b143b1b7a142a14031958092802130539850983295b3849384908443b1ba71ba41b7314031958092805398b1985098b384938491849084438140818031) = box12133_13_gram182_run64 :=
  run_from_eq row12133Orientation.signs 32 61 0x40b880b4b08440b3b062b231324021402130421042b3607270a132402130421072b642b3a073a3b1b7a170a1ba51a041b2313240213042105198a3b4b38442b35183a073ba5140319580538032402130421053985198509893849084518343b142a1403195805380324021304210539850983295b3849384908470b3a3b143b1b7a142a14031958092802130539850983295b3849384908443b1ba71ba41b7314031958092805398b1985098b384938491849084438140818031 box12133_13_gram182_run0_eq (run_from_eq row12133Orientation.signs 32 29 0x40b880b4b08440b3b062b231324021402130421042b3607270a132402130421072b642b3a073a3b1b7a170a1ba51a041b2313240213042105198a3b4b38442b35183a073ba5140319580538032402130421053985198509893849084518343b142a1403195805380324021304210539850983295b38493849084 box12133_13_gram182_run32_eq (box12133_13_gram182_run64_eq))

def box12133_13_gram182 : Tree 12 := .close 93 0x40b880b4b08440b3b062b231324021402130421042b3607270a132402130421072b642b3a073a3b1b7a170a1ba51a041b2313240213042105198a3b4b38442b35183a073ba5140319580538032402130421053985198509893849084518343b142a1403195805380324021304210539850983295b3849384908470b3a3b143b1b7a142a14031958092802130539850983295b3849384908443b1ba71ba41b7314031958092805398b1985098b384938491849084438140818031
private theorem box12133_13_gram182_checked : box12133_13_gram182.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram181_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram182_run (by decide +kernel)

private def box12133_13_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram181_right.bind (run row12133Orientation.signs 32 0xb062b23121303210609521b3b04365b2b2314031958021402130321050989085908442b321b343b1324021304210b38442b3403132402130421043b142a1215032404210b198519850989184908440838031))).map Grid.toRows)
private def box12133_13_gram183_run0 : Option (Grid 12) := box12133_13_gram183_run0Rows.map Grid.ofRows
private theorem box12133_13_gram183_run0_eq : (box12133_13_gram181_right.bind (run row12133Orientation.signs 32 0xb062b23121303210609521b3b04365b2b2314031958021402130321050989085908442b321b343b1324021304210b38442b3403132402130421043b142a1215032404210b198519850989184908440838031)) = box12133_13_gram183_run0 := by decide +kernel

private def box12133_13_gram183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram183_run0.bind (run row12133Orientation.signs 9 0xb062b23121303210609521b3b04365b2b231))).map Grid.toRows)
private def box12133_13_gram183_run32 : Option (Grid 12) := box12133_13_gram183_run32Rows.map Grid.ofRows
private theorem box12133_13_gram183_run32_eq : (box12133_13_gram183_run0.bind (run row12133Orientation.signs 9 0xb062b23121303210609521b3b04365b2b231)) = box12133_13_gram183_run32 := by decide +kernel

private theorem box12133_13_gram183_run : box12133_13_gram181_right.bind (run row12133Orientation.signs 41 0xb062b23121303210609521b3b04365b2b2314031958021402130321050989085908442b321b343b1324021304210b38442b3403132402130421043b142a1215032404210b198519850989184908440838031) = box12133_13_gram183_run32 :=
  run_from_eq row12133Orientation.signs 32 9 0xb062b23121303210609521b3b04365b2b2314031958021402130321050989085908442b321b343b1324021304210b38442b3403132402130421043b142a1215032404210b198519850989184908440838031 box12133_13_gram183_run0_eq (box12133_13_gram183_run32_eq)

def box12133_13_gram183 : Tree 12 := .close 41 0xb062b23121303210609521b3b04365b2b2314031958021402130321050989085908442b321b343b1324021304210b38442b3403132402130421043b142a1215032404210b198519850989184908440838031
private theorem box12133_13_gram183_checked : box12133_13_gram183.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram181_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram183_run (by decide +kernel)

def box12133_13_gram181 : Tree 12 := .split 1 0xba84 1 8 (197880221854728) box12133_13_gram182 box12133_13_gram183
private theorem box12133_13_gram181_checked : box12133_13_gram181.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram180_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram181_run box12133_13_gram181_left_eq box12133_13_gram181_right_eq box12133_13_gram182_checked box12133_13_gram183_checked

private def box12133_13_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram180_right.bind (run row12133Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box12133_13_gram184_run0 : Option (Grid 12) := box12133_13_gram184_run0Rows.map Grid.ofRows
private theorem box12133_13_gram184_run0_eq : (box12133_13_gram180_right.bind (run row12133Orientation.signs 1 0x51a4)) = box12133_13_gram184_run0 := by decide +kernel

private theorem box12133_13_gram184_run : box12133_13_gram180_right.bind (run row12133Orientation.signs 1 0x51a4) = box12133_13_gram184_run0 :=
  box12133_13_gram184_run0_eq

private def box12133_13_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram184_run0 0 0 1 8 (197880221854728) false).map Grid.toRows)
private def box12133_13_gram184_left : Option (Grid 12) := box12133_13_gram184_leftRows.map Grid.ofRows
private theorem box12133_13_gram184_left_eq : splitChild? row12133Orientation.signs box12133_13_gram184_run0 0 0 1 8 (197880221854728) false = box12133_13_gram184_left := by decide +kernel

private def box12133_13_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram184_run0 0 0 1 8 (197880221854728) true).map Grid.toRows)
private def box12133_13_gram184_right : Option (Grid 12) := box12133_13_gram184_rightRows.map Grid.ofRows
private theorem box12133_13_gram184_right_eq : splitChild? row12133Orientation.signs box12133_13_gram184_run0 0 0 1 8 (197880221854728) true = box12133_13_gram184_right := by decide +kernel

private def box12133_13_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram184_left.bind (run row12133Orientation.signs 32 0xb0626032b2312130321021b3b04340312130321021b772b6b7a1b271ba5121303210519821b772b6b7a651a4b7a1b271213095b854b8a6b772b63295ba85a8b4b7a1b5a1b27195809280213072b6b7a63295ba85a8b451a49384908443b1b7a1b2714031213054b853985198a6b772b6b7a63295ba85a8b4b384938443b1b7a1b5a1b2a1ba41958092805398b19851985098a6b7ba85ba84b38493849184908443814081a8418031))).map Grid.toRows)
private def box12133_13_gram185_run0 : Option (Grid 12) := box12133_13_gram185_run0Rows.map Grid.ofRows
private theorem box12133_13_gram185_run0_eq : (box12133_13_gram184_left.bind (run row12133Orientation.signs 32 0xb0626032b2312130321021b3b04340312130321021b772b6b7a1b271ba5121303210519821b772b6b7a651a4b7a1b271213095b854b8a6b772b63295ba85a8b4b7a1b5a1b27195809280213072b6b7a63295ba85a8b451a49384908443b1b7a1b2714031213054b853985198a6b772b6b7a63295ba85a8b4b384938443b1b7a1b5a1b2a1ba41958092805398b19851985098a6b7ba85ba84b38493849184908443814081a8418031)) = box12133_13_gram185_run0 := by decide +kernel

private def box12133_13_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram185_run0.bind (run row12133Orientation.signs 32 0xb0626032b2312130321021b3b04340312130321021b772b6b7a1b271ba5121303210519821b772b6b7a651a4b7a1b271213095b854b8a6b772b63295ba85a8b4b7a1b5a1b27195809280213072b6b7a63295ba85a8b451a49384908443b1b7a1b2714031213054b8))).map Grid.toRows)
private def box12133_13_gram185_run32 : Option (Grid 12) := box12133_13_gram185_run32Rows.map Grid.ofRows
private theorem box12133_13_gram185_run32_eq : (box12133_13_gram185_run0.bind (run row12133Orientation.signs 32 0xb0626032b2312130321021b3b04340312130321021b772b6b7a1b271ba5121303210519821b772b6b7a651a4b7a1b271213095b854b8a6b772b63295ba85a8b4b7a1b5a1b27195809280213072b6b7a63295ba85a8b451a49384908443b1b7a1b2714031213054b8)) = box12133_13_gram185_run32 := by decide +kernel

private def box12133_13_gram185_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram185_run32.bind (run row12133Orientation.signs 20 0xb0626032b2312130321021b3b04340312130321021b772b6b7a1b271ba5121303210519821b772b6))).map Grid.toRows)
private def box12133_13_gram185_run64 : Option (Grid 12) := box12133_13_gram185_run64Rows.map Grid.ofRows
private theorem box12133_13_gram185_run64_eq : (box12133_13_gram185_run32.bind (run row12133Orientation.signs 20 0xb0626032b2312130321021b3b04340312130321021b772b6b7a1b271ba5121303210519821b772b6)) = box12133_13_gram185_run64 := by decide +kernel

private theorem box12133_13_gram185_run : box12133_13_gram184_left.bind (run row12133Orientation.signs 84 0xb0626032b2312130321021b3b04340312130321021b772b6b7a1b271ba5121303210519821b772b6b7a651a4b7a1b271213095b854b8a6b772b63295ba85a8b4b7a1b5a1b27195809280213072b6b7a63295ba85a8b451a49384908443b1b7a1b2714031213054b853985198a6b772b6b7a63295ba85a8b4b384938443b1b7a1b5a1b2a1ba41958092805398b19851985098a6b7ba85ba84b38493849184908443814081a8418031) = box12133_13_gram185_run64 :=
  run_from_eq row12133Orientation.signs 32 52 0xb0626032b2312130321021b3b04340312130321021b772b6b7a1b271ba5121303210519821b772b6b7a651a4b7a1b271213095b854b8a6b772b63295ba85a8b4b7a1b5a1b27195809280213072b6b7a63295ba85a8b451a49384908443b1b7a1b2714031213054b853985198a6b772b6b7a63295ba85a8b4b384938443b1b7a1b5a1b2a1ba41958092805398b19851985098a6b7ba85ba84b38493849184908443814081a8418031 box12133_13_gram185_run0_eq (run_from_eq row12133Orientation.signs 32 20 0xb0626032b2312130321021b3b04340312130321021b772b6b7a1b271ba5121303210519821b772b6b7a651a4b7a1b271213095b854b8a6b772b63295ba85a8b4b7a1b5a1b27195809280213072b6b7a63295ba85a8b451a49384908443b1b7a1b2714031213054b8 box12133_13_gram185_run32_eq (box12133_13_gram185_run64_eq))

def box12133_13_gram185 : Tree 12 := .close 84 0xb0626032b2312130321021b3b04340312130321021b772b6b7a1b271ba5121303210519821b772b6b7a651a4b7a1b271213095b854b8a6b772b63295ba85a8b4b7a1b5a1b27195809280213072b6b7a63295ba85a8b451a49384908443b1b7a1b2714031213054b853985198a6b772b6b7a63295ba85a8b4b384938443b1b7a1b5a1b2a1ba41958092805398b19851985098a6b7ba85ba84b38493849184908443814081a8418031
private theorem box12133_13_gram185_checked : box12133_13_gram185.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram184_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram185_run (by decide +kernel)

private def box12133_13_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram184_right.bind (run row12133Orientation.signs 32 0xb062b23132402130321060a9a6b721b772b6b7a69085a0b4b1a4908442b3b043b06243b1b7a1ba51a951ba41b23140313240421096ba60a95098a6b7b7a6b1a451a4b384908443b1b7a1ba41a0414031a9504250213096ba54b8b5985198ba859085a9b4a8b4b1a4b38443b1ba41a941a041958032404210b1985098a6b7ba85ba84918490844083a8418031))).map Grid.toRows)
private def box12133_13_gram186_run0 : Option (Grid 12) := box12133_13_gram186_run0Rows.map Grid.ofRows
private theorem box12133_13_gram186_run0_eq : (box12133_13_gram184_right.bind (run row12133Orientation.signs 32 0xb062b23132402130321060a9a6b721b772b6b7a69085a0b4b1a4908442b3b043b06243b1b7a1ba51a951ba41b23140313240421096ba60a95098a6b7b7a6b1a451a4b384908443b1b7a1ba41a0414031a9504250213096ba54b8b5985198ba859085a9b4a8b4b1a4b38443b1ba41a941a041958032404210b1985098a6b7ba85ba84918490844083a8418031)) = box12133_13_gram186_run0 := by decide +kernel

private def box12133_13_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram186_run0.bind (run row12133Orientation.signs 32 0xb062b23132402130321060a9a6b721b772b6b7a69085a0b4b1a4908442b3b043b06243b1b7a1ba51a951ba41b23140313240421096ba60a95098a6b7b7a6b1a451a4b384908443b1b7a1ba41))).map Grid.toRows)
private def box12133_13_gram186_run32 : Option (Grid 12) := box12133_13_gram186_run32Rows.map Grid.ofRows
private theorem box12133_13_gram186_run32_eq : (box12133_13_gram186_run0.bind (run row12133Orientation.signs 32 0xb062b23132402130321060a9a6b721b772b6b7a69085a0b4b1a4908442b3b043b06243b1b7a1ba51a951ba41b23140313240421096ba60a95098a6b7b7a6b1a451a4b384908443b1b7a1ba41)) = box12133_13_gram186_run32 := by decide +kernel

private def box12133_13_gram186_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram186_run32.bind (run row12133Orientation.signs 6 0xb062b23132402130321060a9))).map Grid.toRows)
private def box12133_13_gram186_run64 : Option (Grid 12) := box12133_13_gram186_run64Rows.map Grid.ofRows
private theorem box12133_13_gram186_run64_eq : (box12133_13_gram186_run32.bind (run row12133Orientation.signs 6 0xb062b23132402130321060a9)) = box12133_13_gram186_run64 := by decide +kernel

private theorem box12133_13_gram186_run : box12133_13_gram184_right.bind (run row12133Orientation.signs 70 0xb062b23132402130321060a9a6b721b772b6b7a69085a0b4b1a4908442b3b043b06243b1b7a1ba51a951ba41b23140313240421096ba60a95098a6b7b7a6b1a451a4b384908443b1b7a1ba41a0414031a9504250213096ba54b8b5985198ba859085a9b4a8b4b1a4b38443b1ba41a941a041958032404210b1985098a6b7ba85ba84918490844083a8418031) = box12133_13_gram186_run64 :=
  run_from_eq row12133Orientation.signs 32 38 0xb062b23132402130321060a9a6b721b772b6b7a69085a0b4b1a4908442b3b043b06243b1b7a1ba51a951ba41b23140313240421096ba60a95098a6b7b7a6b1a451a4b384908443b1b7a1ba41a0414031a9504250213096ba54b8b5985198ba859085a9b4a8b4b1a4b38443b1ba41a941a041958032404210b1985098a6b7ba85ba84918490844083a8418031 box12133_13_gram186_run0_eq (run_from_eq row12133Orientation.signs 32 6 0xb062b23132402130321060a9a6b721b772b6b7a69085a0b4b1a4908442b3b043b06243b1b7a1ba51a951ba41b23140313240421096ba60a95098a6b7b7a6b1a451a4b384908443b1b7a1ba41 box12133_13_gram186_run32_eq (box12133_13_gram186_run64_eq))

def box12133_13_gram186 : Tree 12 := .close 70 0xb062b23132402130321060a9a6b721b772b6b7a69085a0b4b1a4908442b3b043b06243b1b7a1ba51a951ba41b23140313240421096ba60a95098a6b7b7a6b1a451a4b384908443b1b7a1ba41a0414031a9504250213096ba54b8b5985198ba859085a9b4a8b4b1a4b38443b1ba41a941a041958032404210b1985098a6b7ba85ba84918490844083a8418031
private theorem box12133_13_gram186_checked : box12133_13_gram186.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram184_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram186_run (by decide +kernel)

def box12133_13_gram184 : Tree 12 := .split 1 0x51a4 1 8 (197880221854728) box12133_13_gram185 box12133_13_gram186
private theorem box12133_13_gram184_checked : box12133_13_gram184.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram180_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram184_run box12133_13_gram184_left_eq box12133_13_gram184_right_eq box12133_13_gram185_checked box12133_13_gram186_checked

def box12133_13_gram180 : Tree 12 := .split 13 0x54b84031b580b04343b14031b384b18443b1b498b198b3849184 1 10 (39012147960655) box12133_13_gram181 box12133_13_gram184
private theorem box12133_13_gram180_checked : box12133_13_gram180.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram178_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram180_run box12133_13_gram180_left_eq box12133_13_gram180_right_eq box12133_13_gram181_checked box12133_13_gram184_checked

def box12133_13_gram178 : Tree 12 := .split 9 0x43b190414031b198b3849184438140818031 4 8 (85906717444540) box12133_13_gram179 box12133_13_gram180
private theorem box12133_13_gram178_checked : box12133_13_gram178.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram164_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram178_run box12133_13_gram178_left_eq box12133_13_gram178_right_eq box12133_13_gram179_checked box12133_13_gram180_checked

def box12133_13_gram164 : Tree 12 := .split 1 0x42a1 1 8 (186800457873884) box12133_13_gram165 box12133_13_gram178
theorem box12133_13_gram164_checked : box12133_13_gram164.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram163_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram164_run box12133_13_gram164_left_eq box12133_13_gram164_right_eq box12133_13_gram165_checked box12133_13_gram178_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
