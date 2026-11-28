module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.Bounds

/-! # Gram checks for row 12133 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_14_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram170_left.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_14_gram171_run0 : Option (Grid 12) := box12133_14_gram171_run0Rows.map Grid.ofRows
private theorem box12133_14_gram171_run0_eq : (box12133_14_gram170_left.bind (run row12133Orientation.signs 1 0x8031)) = box12133_14_gram171_run0 := by decide +kernel

private theorem box12133_14_gram171_run : box12133_14_gram170_left.bind (run row12133Orientation.signs 1 0x8031) = box12133_14_gram171_run0 :=
  box12133_14_gram171_run0_eq

private def box12133_14_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram171_run0 0 0 4 8 (86717954804777) false).map Grid.toRows)
private def box12133_14_gram171_left : Option (Grid 12) := box12133_14_gram171_leftRows.map Grid.ofRows
private theorem box12133_14_gram171_left_eq : splitChild? row12133Orientation.signs box12133_14_gram171_run0 0 0 4 8 (86717954804777) false = box12133_14_gram171_left := by decide +kernel

private def box12133_14_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram171_run0 0 0 4 8 (86717954804777) true).map Grid.toRows)
private def box12133_14_gram171_right : Option (Grid 12) := box12133_14_gram171_rightRows.map Grid.ofRows
private theorem box12133_14_gram171_right_eq : splitChild? row12133Orientation.signs box12133_14_gram171_run0 0 0 4 8 (86717954804777) true = box12133_14_gram171_right := by decide +kernel

private def box12133_14_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram171_left.bind (run row12133Orientation.signs 17 0x54b8b580b04343b1903140315398b38443b19384b184b498b198ba84b38491844381))).map Grid.toRows)
private def box12133_14_gram172_run0 : Option (Grid 12) := box12133_14_gram172_run0Rows.map Grid.ofRows
private theorem box12133_14_gram172_run0_eq : (box12133_14_gram171_left.bind (run row12133Orientation.signs 17 0x54b8b580b04343b1903140315398b38443b19384b184b498b198ba84b38491844381)) = box12133_14_gram172_run0 := by decide +kernel

private theorem box12133_14_gram172_run : box12133_14_gram171_left.bind (run row12133Orientation.signs 17 0x54b8b580b04343b1903140315398b38443b19384b184b498b198ba84b38491844381) = box12133_14_gram172_run0 :=
  box12133_14_gram172_run0_eq

private def box12133_14_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram172_run0 0 0 1 10 (40062803476447) false).map Grid.toRows)
private def box12133_14_gram172_left : Option (Grid 12) := box12133_14_gram172_leftRows.map Grid.ofRows
private theorem box12133_14_gram172_left_eq : splitChild? row12133Orientation.signs box12133_14_gram172_run0 0 0 1 10 (40062803476447) false = box12133_14_gram172_left := by decide +kernel

private def box12133_14_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram172_run0 0 0 1 10 (40062803476447) true).map Grid.toRows)
private def box12133_14_gram172_right : Option (Grid 12) := box12133_14_gram172_rightRows.map Grid.ofRows
private theorem box12133_14_gram172_right_eq : splitChild? row12133Orientation.signs box12133_14_gram172_run0 0 0 1 10 (40062803476447) true = box12133_14_gram172_right := by decide +kernel

private def box12133_14_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram172_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_14_gram173_run0 : Option (Grid 12) := box12133_14_gram173_run0Rows.map Grid.ofRows
private theorem box12133_14_gram173_run0_eq : (box12133_14_gram172_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_14_gram173_run0 := by decide +kernel

private theorem box12133_14_gram173_run : box12133_14_gram172_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_14_gram173_run0 :=
  box12133_14_gram173_run0_eq

private def box12133_14_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram173_run0 0 0 1 8 (176214689946537) false).map Grid.toRows)
private def box12133_14_gram173_left : Option (Grid 12) := box12133_14_gram173_leftRows.map Grid.ofRows
private theorem box12133_14_gram173_left_eq : splitChild? row12133Orientation.signs box12133_14_gram173_run0 0 0 1 8 (176214689946537) false = box12133_14_gram173_left := by decide +kernel

private def box12133_14_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram173_run0 0 0 1 8 (176214689946537) true).map Grid.toRows)
private def box12133_14_gram173_right : Option (Grid 12) := box12133_14_gram173_rightRows.map Grid.ofRows
private theorem box12133_14_gram173_right_eq : splitChild? row12133Orientation.signs box12133_14_gram173_run0 0 0 1 8 (176214689946537) true = box12133_14_gram173_right := by decide +kernel

private def box12133_14_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram173_left.bind (run row12133Orientation.signs 32 0x40b8b07670836072b7a187a170a1a871ba5172b65183a073b24387b1a3b1b7a1ba71ba41a041b7315380324042105398b1985098b38493849184908470b343814081a8418031))).map Grid.toRows)
private def box12133_14_gram174_run0 : Option (Grid 12) := box12133_14_gram174_run0Rows.map Grid.ofRows
private theorem box12133_14_gram174_run0_eq : (box12133_14_gram173_left.bind (run row12133Orientation.signs 32 0x40b8b07670836072b7a187a170a1a871ba5172b65183a073b24387b1a3b1b7a1ba71ba41a041b7315380324042105398b1985098b38493849184908470b343814081a8418031)) = box12133_14_gram174_run0 := by decide +kernel

private def box12133_14_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram174_run0.bind (run row12133Orientation.signs 3 0x40b8b0767083))).map Grid.toRows)
private def box12133_14_gram174_run32 : Option (Grid 12) := box12133_14_gram174_run32Rows.map Grid.ofRows
private theorem box12133_14_gram174_run32_eq : (box12133_14_gram174_run0.bind (run row12133Orientation.signs 3 0x40b8b0767083)) = box12133_14_gram174_run32 := by decide +kernel

private theorem box12133_14_gram174_run : box12133_14_gram173_left.bind (run row12133Orientation.signs 35 0x40b8b07670836072b7a187a170a1a871ba5172b65183a073b24387b1a3b1b7a1ba71ba41a041b7315380324042105398b1985098b38493849184908470b343814081a8418031) = box12133_14_gram174_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0x40b8b07670836072b7a187a170a1a871ba5172b65183a073b24387b1a3b1b7a1ba71ba41a041b7315380324042105398b1985098b38493849184908470b343814081a8418031 box12133_14_gram174_run0_eq (box12133_14_gram174_run32_eq)

def box12133_14_gram174 : Tree 12 := .close 35 0x40b8b07670836072b7a187a170a1a871ba5172b65183a073b24387b1a3b1b7a1ba71ba41a041b7315380324042105398b1985098b38493849184908470b343814081a8418031
private theorem box12133_14_gram174_checked : box12133_14_gram174.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram173_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram174_run (by decide +kernel)

private def box12133_14_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram173_right.bind (run row12133Orientation.signs 32 0xb0626032b2312130321021b3324021402130421042b3b04343b132402130421042b3324021304210b38442b3b23140313240421043b14031b38443b1b198b3849184438140818031))).map Grid.toRows)
private def box12133_14_gram175_run0 : Option (Grid 12) := box12133_14_gram175_run0Rows.map Grid.ofRows
private theorem box12133_14_gram175_run0_eq : (box12133_14_gram173_right.bind (run row12133Orientation.signs 32 0xb0626032b2312130321021b3324021402130421042b3b04343b132402130421042b3324021304210b38442b3b23140313240421043b14031b38443b1b198b3849184438140818031)) = box12133_14_gram175_run0 := by decide +kernel

private def box12133_14_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram175_run0.bind (run row12133Orientation.signs 4 0xb0626032b2312130))).map Grid.toRows)
private def box12133_14_gram175_run32 : Option (Grid 12) := box12133_14_gram175_run32Rows.map Grid.ofRows
private theorem box12133_14_gram175_run32_eq : (box12133_14_gram175_run0.bind (run row12133Orientation.signs 4 0xb0626032b2312130)) = box12133_14_gram175_run32 := by decide +kernel

private theorem box12133_14_gram175_run : box12133_14_gram173_right.bind (run row12133Orientation.signs 36 0xb0626032b2312130321021b3324021402130421042b3b04343b132402130421042b3324021304210b38442b3b23140313240421043b14031b38443b1b198b3849184438140818031) = box12133_14_gram175_run32 :=
  run_from_eq row12133Orientation.signs 32 4 0xb0626032b2312130321021b3324021402130421042b3b04343b132402130421042b3324021304210b38442b3b23140313240421043b14031b38443b1b198b3849184438140818031 box12133_14_gram175_run0_eq (box12133_14_gram175_run32_eq)

def box12133_14_gram175 : Tree 12 := .close 36 0xb0626032b2312130321021b3324021402130421042b3b04343b132402130421042b3324021304210b38442b3b23140313240421043b14031b38443b1b198b3849184438140818031
private theorem box12133_14_gram175_checked : box12133_14_gram175.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram173_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram175_run (by decide +kernel)

def box12133_14_gram173 : Tree 12 := .split 1 0x42a1 1 8 (176214689946537) box12133_14_gram174 box12133_14_gram175
private theorem box12133_14_gram173_checked : box12133_14_gram173.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram172_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram173_run box12133_14_gram173_left_eq box12133_14_gram173_right_eq box12133_14_gram174_checked box12133_14_gram175_checked

private def box12133_14_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram172_right.bind (run row12133Orientation.signs 2 0x51a442a1))).map Grid.toRows)
private def box12133_14_gram176_run0 : Option (Grid 12) := box12133_14_gram176_run0Rows.map Grid.ofRows
private theorem box12133_14_gram176_run0_eq : (box12133_14_gram172_right.bind (run row12133Orientation.signs 2 0x51a442a1)) = box12133_14_gram176_run0 := by decide +kernel

private theorem box12133_14_gram176_run : box12133_14_gram172_right.bind (run row12133Orientation.signs 2 0x51a442a1) = box12133_14_gram176_run0 :=
  box12133_14_gram176_run0_eq

private def box12133_14_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram176_run0 0 0 1 8 (176214689946537) false).map Grid.toRows)
private def box12133_14_gram176_left : Option (Grid 12) := box12133_14_gram176_leftRows.map Grid.ofRows
private theorem box12133_14_gram176_left_eq : splitChild? row12133Orientation.signs box12133_14_gram176_run0 0 0 1 8 (176214689946537) false = box12133_14_gram176_left := by decide +kernel

private def box12133_14_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram176_run0 0 0 1 8 (176214689946537) true).map Grid.toRows)
private def box12133_14_gram176_right : Option (Grid 12) := box12133_14_gram176_rightRows.map Grid.ofRows
private theorem box12133_14_gram176_right_eq : splitChild? row12133Orientation.signs box12133_14_gram176_run0 0 0 1 8 (176214689946537) true = box12133_14_gram176_right := by decide +kernel

private def box12133_14_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram176_left.bind (run row12133Orientation.signs 26 0xb3212130321021b32140321021b772b642b3b7a1b231324021402130ba8542b3b731b23132404210b198918443814081a8418031))).map Grid.toRows)
private def box12133_14_gram177_run0 : Option (Grid 12) := box12133_14_gram177_run0Rows.map Grid.ofRows
private theorem box12133_14_gram177_run0_eq : (box12133_14_gram176_left.bind (run row12133Orientation.signs 26 0xb3212130321021b32140321021b772b642b3b7a1b231324021402130ba8542b3b731b23132404210b198918443814081a8418031)) = box12133_14_gram177_run0 := by decide +kernel

private theorem box12133_14_gram177_run : box12133_14_gram176_left.bind (run row12133Orientation.signs 26 0xb3212130321021b32140321021b772b642b3b7a1b231324021402130ba8542b3b731b23132404210b198918443814081a8418031) = box12133_14_gram177_run0 :=
  box12133_14_gram177_run0_eq

def box12133_14_gram177 : Tree 12 := .close 26 0xb3212130321021b32140321021b772b642b3b7a1b231324021402130ba8542b3b731b23132404210b198918443814081a8418031
private theorem box12133_14_gram177_checked : box12133_14_gram177.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram176_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram177_run (by decide +kernel)

private def box12133_14_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram176_right.bind (run row12133Orientation.signs 32 0x20b660b26072b062b2a1a271ba51a25172512130321021ba72b651a470b36072b7a175a1b2a1ba51a2512130321054b821b772b6b7a651a470b35183b043b7a1b5a1b2a1ba51a25140315380213054b853985098a6b7b7a651a4b384938443b1b7a1b5a1ba513240421054b851a4b3849084518343b1b5a14031538054b853985098a6b7ba85b38493849084518343b1b7a1b5a1ba41403153805398b1985098ba85ba84b384938491849084518343814081a8418031))).map Grid.toRows)
private def box12133_14_gram178_run0 : Option (Grid 12) := box12133_14_gram178_run0Rows.map Grid.ofRows
private theorem box12133_14_gram178_run0_eq : (box12133_14_gram176_right.bind (run row12133Orientation.signs 32 0x20b660b26072b062b2a1a271ba51a25172512130321021ba72b651a470b36072b7a175a1b2a1ba51a2512130321054b821b772b6b7a651a470b35183b043b7a1b5a1b2a1ba51a25140315380213054b853985098a6b7b7a651a4b384938443b1b7a1b5a1ba513240421054b851a4b3849084518343b1b5a14031538054b853985098a6b7ba85b38493849084518343b1b7a1b5a1ba41403153805398b1985098ba85ba84b384938491849084518343814081a8418031)) = box12133_14_gram178_run0 := by decide +kernel

private def box12133_14_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram178_run0.bind (run row12133Orientation.signs 32 0x20b660b26072b062b2a1a271ba51a25172512130321021ba72b651a470b36072b7a175a1b2a1ba51a2512130321054b821b772b6b7a651a470b35183b043b7a1b5a1b2a1ba51a25140315380213054b853985098a6b7b7a651a4b384938443b1b7a1b5a1ba513240421054b851a4b3849084518343b1))).map Grid.toRows)
private def box12133_14_gram178_run32 : Option (Grid 12) := box12133_14_gram178_run32Rows.map Grid.ofRows
private theorem box12133_14_gram178_run32_eq : (box12133_14_gram178_run0.bind (run row12133Orientation.signs 32 0x20b660b26072b062b2a1a271ba51a25172512130321021ba72b651a470b36072b7a175a1b2a1ba51a2512130321054b821b772b6b7a651a470b35183b043b7a1b5a1b2a1ba51a25140315380213054b853985098a6b7b7a651a4b384938443b1b7a1b5a1ba513240421054b851a4b3849084518343b1)) = box12133_14_gram178_run32 := by decide +kernel

private def box12133_14_gram178_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram178_run32.bind (run row12133Orientation.signs 27 0x20b660b26072b062b2a1a271ba51a25172512130321021ba72b651a470b36072b7a175a1b2a1ba51a2512130321054b821b772b6b7a6))).map Grid.toRows)
private def box12133_14_gram178_run64 : Option (Grid 12) := box12133_14_gram178_run64Rows.map Grid.ofRows
private theorem box12133_14_gram178_run64_eq : (box12133_14_gram178_run32.bind (run row12133Orientation.signs 27 0x20b660b26072b062b2a1a271ba51a25172512130321021ba72b651a470b36072b7a175a1b2a1ba51a2512130321054b821b772b6b7a6)) = box12133_14_gram178_run64 := by decide +kernel

private theorem box12133_14_gram178_run : box12133_14_gram176_right.bind (run row12133Orientation.signs 91 0x20b660b26072b062b2a1a271ba51a25172512130321021ba72b651a470b36072b7a175a1b2a1ba51a2512130321054b821b772b6b7a651a470b35183b043b7a1b5a1b2a1ba51a25140315380213054b853985098a6b7b7a651a4b384938443b1b7a1b5a1ba513240421054b851a4b3849084518343b1b5a14031538054b853985098a6b7ba85b38493849084518343b1b7a1b5a1ba41403153805398b1985098ba85ba84b384938491849084518343814081a8418031) = box12133_14_gram178_run64 :=
  run_from_eq row12133Orientation.signs 32 59 0x20b660b26072b062b2a1a271ba51a25172512130321021ba72b651a470b36072b7a175a1b2a1ba51a2512130321054b821b772b6b7a651a470b35183b043b7a1b5a1b2a1ba51a25140315380213054b853985098a6b7b7a651a4b384938443b1b7a1b5a1ba513240421054b851a4b3849084518343b1b5a14031538054b853985098a6b7ba85b38493849084518343b1b7a1b5a1ba41403153805398b1985098ba85ba84b384938491849084518343814081a8418031 box12133_14_gram178_run0_eq (run_from_eq row12133Orientation.signs 32 27 0x20b660b26072b062b2a1a271ba51a25172512130321021ba72b651a470b36072b7a175a1b2a1ba51a2512130321054b821b772b6b7a651a470b35183b043b7a1b5a1b2a1ba51a25140315380213054b853985098a6b7b7a651a4b384938443b1b7a1b5a1ba513240421054b851a4b3849084518343b1 box12133_14_gram178_run32_eq (box12133_14_gram178_run64_eq))

def box12133_14_gram178 : Tree 12 := .close 91 0x20b660b26072b062b2a1a271ba51a25172512130321021ba72b651a470b36072b7a175a1b2a1ba51a2512130321054b821b772b6b7a651a470b35183b043b7a1b5a1b2a1ba51a25140315380213054b853985098a6b7b7a651a4b384938443b1b7a1b5a1ba513240421054b851a4b3849084518343b1b5a14031538054b853985098a6b7ba85b38493849084518343b1b7a1b5a1ba41403153805398b1985098ba85ba84b384938491849084518343814081a8418031
private theorem box12133_14_gram178_checked : box12133_14_gram178.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram176_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram178_run (by decide +kernel)

def box12133_14_gram176 : Tree 12 := .split 2 0x51a442a1 1 8 (176214689946537) box12133_14_gram177 box12133_14_gram178
private theorem box12133_14_gram176_checked : box12133_14_gram176.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram172_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram176_run box12133_14_gram176_left_eq box12133_14_gram176_right_eq box12133_14_gram177_checked box12133_14_gram178_checked

def box12133_14_gram172 : Tree 12 := .split 17 0x54b8b580b04343b1903140315398b38443b19384b184b498b198ba84b38491844381 1 10 (40062803476447) box12133_14_gram173 box12133_14_gram176
private theorem box12133_14_gram172_checked : box12133_14_gram172.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram171_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram172_run box12133_14_gram172_left_eq box12133_14_gram172_right_eq box12133_14_gram173_checked box12133_14_gram176_checked

private def box12133_14_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram171_right.bind (run row12133Orientation.signs 18 0x51835398938443b153805098b384908474b143b1ba71b7319031b498b198ba8491844081))).map Grid.toRows)
private def box12133_14_gram179_run0 : Option (Grid 12) := box12133_14_gram179_run0Rows.map Grid.ofRows
private theorem box12133_14_gram179_run0_eq : (box12133_14_gram171_right.bind (run row12133Orientation.signs 18 0x51835398938443b153805098b384908474b143b1ba71b7319031b498b198ba8491844081)) = box12133_14_gram179_run0 := by decide +kernel

private theorem box12133_14_gram179_run : box12133_14_gram171_right.bind (run row12133Orientation.signs 18 0x51835398938443b153805098b384908474b143b1ba71b7319031b498b198ba8491844081) = box12133_14_gram179_run0 :=
  box12133_14_gram179_run0_eq

private def box12133_14_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram179_run0 0 0 1 10 (40062803476447) false).map Grid.toRows)
private def box12133_14_gram179_left : Option (Grid 12) := box12133_14_gram179_leftRows.map Grid.ofRows
private theorem box12133_14_gram179_left_eq : splitChild? row12133Orientation.signs box12133_14_gram179_run0 0 0 1 10 (40062803476447) false = box12133_14_gram179_left := by decide +kernel

private def box12133_14_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram179_run0 0 0 1 10 (40062803476447) true).map Grid.toRows)
private def box12133_14_gram179_right : Option (Grid 12) := box12133_14_gram179_rightRows.map Grid.ofRows
private theorem box12133_14_gram179_right_eq : splitChild? row12133Orientation.signs box12133_14_gram179_run0 0 0 1 10 (40062803476447) true = box12133_14_gram179_right := by decide +kernel

private def box12133_14_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram179_left.bind (run row12133Orientation.signs 32 0x40b880b4b08440b3b062b2712130321072b66072b2712130321021b772b6b27172b6b7a6b271a6b772b6b7a1b2a1ba85ba84a871708387a1a871a21087b4b7a1b5a174a1ba41a841a041))).map Grid.toRows)
private def box12133_14_gram180_run0 : Option (Grid 12) := box12133_14_gram180_run0Rows.map Grid.ofRows
private theorem box12133_14_gram180_run0_eq : (box12133_14_gram179_left.bind (run row12133Orientation.signs 32 0x40b880b4b08440b3b062b2712130321072b66072b2712130321021b772b6b27172b6b7a6b271a6b772b6b7a1b2a1ba85ba84a871708387a1a871a21087b4b7a1b5a174a1ba41a841a041)) = box12133_14_gram180_run0 := by decide +kernel

private def box12133_14_gram180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram180_run0.bind (run row12133Orientation.signs 5 0x40b880b4b08440b3b062))).map Grid.toRows)
private def box12133_14_gram180_run32 : Option (Grid 12) := box12133_14_gram180_run32Rows.map Grid.ofRows
private theorem box12133_14_gram180_run32_eq : (box12133_14_gram180_run0.bind (run row12133Orientation.signs 5 0x40b880b4b08440b3b062)) = box12133_14_gram180_run32 := by decide +kernel

private theorem box12133_14_gram180_run : box12133_14_gram179_left.bind (run row12133Orientation.signs 37 0x40b880b4b08440b3b062b2712130321072b66072b2712130321021b772b6b27172b6b7a6b271a6b772b6b7a1b2a1ba85ba84a871708387a1a871a21087b4b7a1b5a174a1ba41a841a041) = box12133_14_gram180_run32 :=
  run_from_eq row12133Orientation.signs 32 5 0x40b880b4b08440b3b062b2712130321072b66072b2712130321021b772b6b27172b6b7a6b271a6b772b6b7a1b2a1ba85ba84a871708387a1a871a21087b4b7a1b5a174a1ba41a841a041 box12133_14_gram180_run0_eq (box12133_14_gram180_run32_eq)

def box12133_14_gram180 : Tree 12 := .close 37 0x40b880b4b08440b3b062b2712130321072b66072b2712130321021b772b6b27172b6b7a6b271a6b772b6b7a1b2a1ba85ba84a871708387a1a871a21087b4b7a1b5a174a1ba41a841a041
private theorem box12133_14_gram180_checked : box12133_14_gram180.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram179_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram180_run (by decide +kernel)

private def box12133_14_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram179_right.bind (run row12133Orientation.signs 8 0xb5a1ba85b5a1ba85b5a142a1ba41a841))).map Grid.toRows)
private def box12133_14_gram181_run0 : Option (Grid 12) := box12133_14_gram181_run0Rows.map Grid.ofRows
private theorem box12133_14_gram181_run0_eq : (box12133_14_gram179_right.bind (run row12133Orientation.signs 8 0xb5a1ba85b5a1ba85b5a142a1ba41a841)) = box12133_14_gram181_run0 := by decide +kernel

private theorem box12133_14_gram181_run : box12133_14_gram179_right.bind (run row12133Orientation.signs 8 0xb5a1ba85b5a1ba85b5a142a1ba41a841) = box12133_14_gram181_run0 :=
  box12133_14_gram181_run0_eq

private def box12133_14_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram181_run0 0 0 1 8 (176214689946537) false).map Grid.toRows)
private def box12133_14_gram181_left : Option (Grid 12) := box12133_14_gram181_leftRows.map Grid.ofRows
private theorem box12133_14_gram181_left_eq : splitChild? row12133Orientation.signs box12133_14_gram181_run0 0 0 1 8 (176214689946537) false = box12133_14_gram181_left := by decide +kernel

private def box12133_14_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram181_run0 0 0 1 8 (176214689946537) true).map Grid.toRows)
private def box12133_14_gram181_right : Option (Grid 12) := box12133_14_gram181_rightRows.map Grid.ofRows
private theorem box12133_14_gram181_right_eq : splitChild? row12133Orientation.signs box12133_14_gram181_run0 0 0 1 8 (176214689946537) true = box12133_14_gram181_right := by decide +kernel

private def box12133_14_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram181_left.bind (run row12133Orientation.signs 21 0xb3212130321021b772b6b7a1ba51b731b231518032404210b1985098b384918490845183438140818031))).map Grid.toRows)
private def box12133_14_gram182_run0 : Option (Grid 12) := box12133_14_gram182_run0Rows.map Grid.ofRows
private theorem box12133_14_gram182_run0_eq : (box12133_14_gram181_left.bind (run row12133Orientation.signs 21 0xb3212130321021b772b6b7a1ba51b731b231518032404210b1985098b384918490845183438140818031)) = box12133_14_gram182_run0 := by decide +kernel

private theorem box12133_14_gram182_run : box12133_14_gram181_left.bind (run row12133Orientation.signs 21 0xb3212130321021b772b6b7a1ba51b731b231518032404210b1985098b384918490845183438140818031) = box12133_14_gram182_run0 :=
  box12133_14_gram182_run0_eq

def box12133_14_gram182 : Tree 12 := .close 21 0xb3212130321021b772b6b7a1ba51b731b231518032404210b1985098b384918490845183438140818031
private theorem box12133_14_gram182_checked : box12133_14_gram182.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram181_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram182_run (by decide +kernel)

private def box12133_14_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram181_right.bind (run row12133Orientation.signs 32 0x20b660b26072b062b23121402130321021b772b6b7a642b370b3b0436072b7a1ba51b23121303210a6b721b772b6b7a651a4b38470b3b7a1b271ba51213054b8b5985198a6b772b65183b243b04343b1b7a1ba41b73195805380324042105398b1985098ba85b38493849184908443814081a8418031))).map Grid.toRows)
private def box12133_14_gram183_run0 : Option (Grid 12) := box12133_14_gram183_run0Rows.map Grid.ofRows
private theorem box12133_14_gram183_run0_eq : (box12133_14_gram181_right.bind (run row12133Orientation.signs 32 0x20b660b26072b062b23121402130321021b772b6b7a642b370b3b0436072b7a1ba51b23121303210a6b721b772b6b7a651a4b38470b3b7a1b271ba51213054b8b5985198a6b772b65183b243b04343b1b7a1ba41b73195805380324042105398b1985098ba85b38493849184908443814081a8418031)) = box12133_14_gram183_run0 := by decide +kernel

private def box12133_14_gram183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram183_run0.bind (run row12133Orientation.signs 27 0x20b660b26072b062b23121402130321021b772b6b7a642b370b3b0436072b7a1ba51b23121303210a6b721b772b6b7a651a4b38470b3))).map Grid.toRows)
private def box12133_14_gram183_run32 : Option (Grid 12) := box12133_14_gram183_run32Rows.map Grid.ofRows
private theorem box12133_14_gram183_run32_eq : (box12133_14_gram183_run0.bind (run row12133Orientation.signs 27 0x20b660b26072b062b23121402130321021b772b6b7a642b370b3b0436072b7a1ba51b23121303210a6b721b772b6b7a651a4b38470b3)) = box12133_14_gram183_run32 := by decide +kernel

private theorem box12133_14_gram183_run : box12133_14_gram181_right.bind (run row12133Orientation.signs 59 0x20b660b26072b062b23121402130321021b772b6b7a642b370b3b0436072b7a1ba51b23121303210a6b721b772b6b7a651a4b38470b3b7a1b271ba51213054b8b5985198a6b772b65183b243b04343b1b7a1ba41b73195805380324042105398b1985098ba85b38493849184908443814081a8418031) = box12133_14_gram183_run32 :=
  run_from_eq row12133Orientation.signs 32 27 0x20b660b26072b062b23121402130321021b772b6b7a642b370b3b0436072b7a1ba51b23121303210a6b721b772b6b7a651a4b38470b3b7a1b271ba51213054b8b5985198a6b772b65183b243b04343b1b7a1ba41b73195805380324042105398b1985098ba85b38493849184908443814081a8418031 box12133_14_gram183_run0_eq (box12133_14_gram183_run32_eq)

def box12133_14_gram183 : Tree 12 := .close 59 0x20b660b26072b062b23121402130321021b772b6b7a642b370b3b0436072b7a1ba51b23121303210a6b721b772b6b7a651a4b38470b3b7a1b271ba51213054b8b5985198a6b772b65183b243b04343b1b7a1ba41b73195805380324042105398b1985098ba85b38493849184908443814081a8418031
private theorem box12133_14_gram183_checked : box12133_14_gram183.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram181_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram183_run (by decide +kernel)

def box12133_14_gram181 : Tree 12 := .split 8 0xb5a1ba85b5a1ba85b5a142a1ba41a841 1 8 (176214689946537) box12133_14_gram182 box12133_14_gram183
private theorem box12133_14_gram181_checked : box12133_14_gram181.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram179_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram181_run box12133_14_gram181_left_eq box12133_14_gram181_right_eq box12133_14_gram182_checked box12133_14_gram183_checked

def box12133_14_gram179 : Tree 12 := .split 18 0x51835398938443b153805098b384908474b143b1ba71b7319031b498b198ba8491844081 1 10 (40062803476447) box12133_14_gram180 box12133_14_gram181
private theorem box12133_14_gram179_checked : box12133_14_gram179.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram171_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram179_run box12133_14_gram179_left_eq box12133_14_gram179_right_eq box12133_14_gram180_checked box12133_14_gram181_checked

def box12133_14_gram171 : Tree 12 := .split 1 0x8031 4 8 (86717954804777) box12133_14_gram172 box12133_14_gram179
theorem box12133_14_gram171_checked : box12133_14_gram171.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram170_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram171_run box12133_14_gram171_left_eq box12133_14_gram171_right_eq box12133_14_gram172_checked box12133_14_gram179_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
