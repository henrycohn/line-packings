module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box15.Bounds

/-! # Gram checks for row 12864 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12864_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram4_right.bind (run row12864Orientation.signs 10 0x70838173403143b7b98763878796869597657465))).map Grid.toRows)
private def box12864_15_gram30_run0 : Option (Grid 12) := box12864_15_gram30_run0Rows.map Grid.ofRows
private theorem box12864_15_gram30_run0_eq : (box12864_15_gram4_right.bind (run row12864Orientation.signs 10 0x70838173403143b7b98763878796869597657465)) = box12864_15_gram30_run0 := by decide +kernel

private theorem box12864_15_gram30_run : box12864_15_gram4_right.bind (run row12864Orientation.signs 10 0x70838173403143b7b98763878796869597657465) = box12864_15_gram30_run0 :=
  box12864_15_gram30_run0_eq

private def box12864_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_15_gram30_run0 0 0 4 6 (-74831993377562) false).map Grid.toRows)
private def box12864_15_gram30_left : Option (Grid 12) := box12864_15_gram30_leftRows.map Grid.ofRows
private theorem box12864_15_gram30_left_eq : splitChild? row12864Orientation.signs box12864_15_gram30_run0 0 0 4 6 (-74831993377562) false = box12864_15_gram30_left := by decide +kernel

private def box12864_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_15_gram30_run0 0 0 4 6 (-74831993377562) true).map Grid.toRows)
private def box12864_15_gram30_right : Option (Grid 12) := box12864_15_gram30_rightRows.map Grid.ofRows
private theorem box12864_15_gram30_right_eq : splitChild? row12864Orientation.signs box12864_15_gram30_run0 0 0 4 6 (-74831993377562) true = box12864_15_gram30_right := by decide +kernel

private def box12864_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram30_left.bind (run row12864Orientation.signs 26 0x53626352321021a992b66375b26575a465a4a9645364a654645391a25362b952324043b792b674a57465b265426563b465a45364))).map Grid.toRows)
private def box12864_15_gram31_run0 : Option (Grid 12) := box12864_15_gram31_run0Rows.map Grid.ofRows
private theorem box12864_15_gram31_run0_eq : (box12864_15_gram30_left.bind (run row12864Orientation.signs 26 0x53626352321021a992b66375b26575a465a4a9645364a654645391a25362b952324043b792b674a57465b265426563b465a45364)) = box12864_15_gram31_run0 := by decide +kernel

private theorem box12864_15_gram31_run : box12864_15_gram30_left.bind (run row12864Orientation.signs 26 0x53626352321021a992b66375b26575a465a4a9645364a654645391a25362b952324043b792b674a57465b265426563b465a45364) = box12864_15_gram31_run0 :=
  box12864_15_gram31_run0_eq

def box12864_15_gram31 : Tree 12 := .close 26 0x53626352321021a992b66375b26575a465a4a9645364a654645391a25362b952324043b792b674a57465b265426563b465a45364
private theorem box12864_15_gram31_checked : box12864_15_gram31.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram30_left = true :=
  Tree.checkToFrom_close_eq box12864_15_gram31_run (by decide +kernel)

private theorem box12864_15_gram32_run : box12864_15_gram30_right.bind (run row12864Orientation.signs 0 0x0) = box12864_15_gram30_right :=
  run_from_zero row12864Orientation.signs 0 box12864_15_gram30_right

private def box12864_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_15_gram30_right 0 0 5 6 (130561887019912) false).map Grid.toRows)
private def box12864_15_gram32_left : Option (Grid 12) := box12864_15_gram32_leftRows.map Grid.ofRows
private theorem box12864_15_gram32_left_eq : splitChild? row12864Orientation.signs box12864_15_gram30_right 0 0 5 6 (130561887019912) false = box12864_15_gram32_left := by decide +kernel

private def box12864_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_15_gram30_right 0 0 5 6 (130561887019912) true).map Grid.toRows)
private def box12864_15_gram32_right : Option (Grid 12) := box12864_15_gram32_rightRows.map Grid.ofRows
private theorem box12864_15_gram32_right_eq : splitChild? row12864Orientation.signs box12864_15_gram30_right 0 0 5 6 (130561887019912) true = box12864_15_gram32_right := by decide +kernel

private def box12864_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram32_left.bind (run row12864Orientation.signs 32 0x759697b8b95292b6b95292b6b952b38785b692b6b796b952403197b843b792b6b79686b5b95297b885b692b6b95292b6b79686b5b95297b885b692b6b79686b5b95285b692b6b265))).map Grid.toRows)
private def box12864_15_gram33_run0 : Option (Grid 12) := box12864_15_gram33_run0Rows.map Grid.ofRows
private theorem box12864_15_gram33_run0_eq : (box12864_15_gram32_left.bind (run row12864Orientation.signs 32 0x759697b8b95292b6b95292b6b952b38785b692b6b796b952403197b843b792b6b79686b5b95297b885b692b6b95292b6b79686b5b95297b885b692b6b79686b5b95285b692b6b265)) = box12864_15_gram33_run0 := by decide +kernel

private def box12864_15_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram33_run0.bind (run row12864Orientation.signs 4 0x759697b8b95292b6))).map Grid.toRows)
private def box12864_15_gram33_run32 : Option (Grid 12) := box12864_15_gram33_run32Rows.map Grid.ofRows
private theorem box12864_15_gram33_run32_eq : (box12864_15_gram33_run0.bind (run row12864Orientation.signs 4 0x759697b8b95292b6)) = box12864_15_gram33_run32 := by decide +kernel

private theorem box12864_15_gram33_run : box12864_15_gram32_left.bind (run row12864Orientation.signs 36 0x759697b8b95292b6b95292b6b952b38785b692b6b796b952403197b843b792b6b79686b5b95297b885b692b6b95292b6b79686b5b95297b885b692b6b79686b5b95285b692b6b265) = box12864_15_gram33_run32 :=
  run_from_eq row12864Orientation.signs 32 4 0x759697b8b95292b6b95292b6b952b38785b692b6b796b952403197b843b792b6b79686b5b95297b885b692b6b95292b6b79686b5b95297b885b692b6b79686b5b95285b692b6b265 box12864_15_gram33_run0_eq (box12864_15_gram33_run32_eq)

private def box12864_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_15_gram33_run32 0 0 4 6 (-52354182665582) false).map Grid.toRows)
private def box12864_15_gram33_left : Option (Grid 12) := box12864_15_gram33_leftRows.map Grid.ofRows
private theorem box12864_15_gram33_left_eq : splitChild? row12864Orientation.signs box12864_15_gram33_run32 0 0 4 6 (-52354182665582) false = box12864_15_gram33_left := by decide +kernel

private def box12864_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_15_gram33_run32 0 0 4 6 (-52354182665582) true).map Grid.toRows)
private def box12864_15_gram33_right : Option (Grid 12) := box12864_15_gram33_rightRows.map Grid.ofRows
private theorem box12864_15_gram33_right_eq : splitChild? row12864Orientation.signs box12864_15_gram33_run32 0 0 4 6 (-52354182665582) true = box12864_15_gram33_right := by decide +kernel

private def box12864_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram33_left.bind (run row12864Orientation.signs 32 0x312021b632b5536261522130321051b721b66395b1a2536261522130321021ba51b76395ba7575a4a164b1a2536261522130321021ba51b774a56395ba7575a4a164b1a2536261522130321021ba51b774a56395ba7575a4a164b1a2536261522130321021ba51b774a56395ba7575a4b1a253622130321021bab18774a5ba7575a4b164516474a575a4619491a274a5746563b4ba64a9645364a654))).map Grid.toRows)
private def box12864_15_gram34_run0 : Option (Grid 12) := box12864_15_gram34_run0Rows.map Grid.ofRows
private theorem box12864_15_gram34_run0_eq : (box12864_15_gram33_left.bind (run row12864Orientation.signs 32 0x312021b632b5536261522130321051b721b66395b1a2536261522130321021ba51b76395ba7575a4a164b1a2536261522130321021ba51b774a56395ba7575a4a164b1a2536261522130321021ba51b774a56395ba7575a4a164b1a2536261522130321021ba51b774a56395ba7575a4b1a253622130321021bab18774a5ba7575a4b164516474a575a4619491a274a5746563b4ba64a9645364a654)) = box12864_15_gram34_run0 := by decide +kernel

private def box12864_15_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram34_run0.bind (run row12864Orientation.signs 32 0x312021b632b5536261522130321051b721b66395b1a2536261522130321021ba51b76395ba7575a4a164b1a2536261522130321021ba51b774a56395ba7575a4a164b1a2536261522130321021ba51b774a56395ba7575a4a164b1a2))).map Grid.toRows)
private def box12864_15_gram34_run32 : Option (Grid 12) := box12864_15_gram34_run32Rows.map Grid.ofRows
private theorem box12864_15_gram34_run32_eq : (box12864_15_gram34_run0.bind (run row12864Orientation.signs 32 0x312021b632b5536261522130321051b721b66395b1a2536261522130321021ba51b76395ba7575a4a164b1a2536261522130321021ba51b774a56395ba7575a4a164b1a2536261522130321021ba51b774a56395ba7575a4a164b1a2)) = box12864_15_gram34_run32 := by decide +kernel

private def box12864_15_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram34_run32.bind (run row12864Orientation.signs 14 0x312021b632b5536261522130321051b721b66395b1a2536261522130))).map Grid.toRows)
private def box12864_15_gram34_run64 : Option (Grid 12) := box12864_15_gram34_run64Rows.map Grid.ofRows
private theorem box12864_15_gram34_run64_eq : (box12864_15_gram34_run32.bind (run row12864Orientation.signs 14 0x312021b632b5536261522130321051b721b66395b1a2536261522130)) = box12864_15_gram34_run64 := by decide +kernel

private theorem box12864_15_gram34_run : box12864_15_gram33_left.bind (run row12864Orientation.signs 78 0x312021b632b5536261522130321051b721b66395b1a2536261522130321021ba51b76395ba7575a4a164b1a2536261522130321021ba51b774a56395ba7575a4a164b1a2536261522130321021ba51b774a56395ba7575a4a164b1a2536261522130321021ba51b774a56395ba7575a4b1a253622130321021bab18774a5ba7575a4b164516474a575a4619491a274a5746563b4ba64a9645364a654) = box12864_15_gram34_run64 :=
  run_from_eq row12864Orientation.signs 32 46 0x312021b632b5536261522130321051b721b66395b1a2536261522130321021ba51b76395ba7575a4a164b1a2536261522130321021ba51b774a56395ba7575a4a164b1a2536261522130321021ba51b774a56395ba7575a4a164b1a2536261522130321021ba51b774a56395ba7575a4b1a253622130321021bab18774a5ba7575a4b164516474a575a4619491a274a5746563b4ba64a9645364a654 box12864_15_gram34_run0_eq (run_from_eq row12864Orientation.signs 32 14 0x312021b632b5536261522130321051b721b66395b1a2536261522130321021ba51b76395ba7575a4a164b1a2536261522130321021ba51b774a56395ba7575a4a164b1a2536261522130321021ba51b774a56395ba7575a4a164b1a2 box12864_15_gram34_run32_eq (box12864_15_gram34_run64_eq))

def box12864_15_gram34 : Tree 12 := .close 78 0x312021b632b5536261522130321051b721b66395b1a2536261522130321021ba51b76395ba7575a4a164b1a2536261522130321021ba51b774a56395ba7575a4a164b1a2536261522130321021ba51b774a56395ba7575a4a164b1a2536261522130321021ba51b774a56395ba7575a4b1a253622130321021bab18774a5ba7575a4b164516474a575a4619491a274a5746563b4ba64a9645364a654
private theorem box12864_15_gram34_checked : box12864_15_gram34.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram33_left = true :=
  Tree.checkToFrom_close_eq box12864_15_gram34_run (by decide +kernel)

private def box12864_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram33_right.bind (run row12864Orientation.signs 6 0x9087749697b842b6b9645364))).map Grid.toRows)
private def box12864_15_gram35_run0 : Option (Grid 12) := box12864_15_gram35_run0Rows.map Grid.ofRows
private theorem box12864_15_gram35_run0_eq : (box12864_15_gram33_right.bind (run row12864Orientation.signs 6 0x9087749697b842b6b9645364)) = box12864_15_gram35_run0 := by decide +kernel

private theorem box12864_15_gram35_run : box12864_15_gram33_right.bind (run row12864Orientation.signs 6 0x9087749697b842b6b9645364) = box12864_15_gram35_run0 :=
  box12864_15_gram35_run0_eq

private def box12864_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_15_gram35_run0 0 0 5 6 (116188620290904) false).map Grid.toRows)
private def box12864_15_gram35_left : Option (Grid 12) := box12864_15_gram35_leftRows.map Grid.ofRows
private theorem box12864_15_gram35_left_eq : splitChild? row12864Orientation.signs box12864_15_gram35_run0 0 0 5 6 (116188620290904) false = box12864_15_gram35_left := by decide +kernel

private def box12864_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_15_gram35_run0 0 0 5 6 (116188620290904) true).map Grid.toRows)
private def box12864_15_gram35_right : Option (Grid 12) := box12864_15_gram35_rightRows.map Grid.ofRows
private theorem box12864_15_gram35_right_eq : splitChild? row12864Orientation.signs box12864_15_gram35_run0 0 0 5 6 (116188620290904) true = box12864_15_gram35_right := by decide +kernel

private def box12864_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram35_left.bind (run row12864Orientation.signs 32 0xa4757465758385735362324187b085b02130432070b8b0989076639570856085b0656043639250825362b05260525042324140314320508785b692b682b6759686b5b2654265))).map Grid.toRows)
private def box12864_15_gram36_run0 : Option (Grid 12) := box12864_15_gram36_run0Rows.map Grid.ofRows
private theorem box12864_15_gram36_run0_eq : (box12864_15_gram35_left.bind (run row12864Orientation.signs 32 0xa4757465758385735362324187b085b02130432070b8b0989076639570856085b0656043639250825362b05260525042324140314320508785b692b682b6759686b5b2654265)) = box12864_15_gram36_run0 := by decide +kernel

private def box12864_15_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram36_run0.bind (run row12864Orientation.signs 3 0xa47574657583))).map Grid.toRows)
private def box12864_15_gram36_run32 : Option (Grid 12) := box12864_15_gram36_run32Rows.map Grid.ofRows
private theorem box12864_15_gram36_run32_eq : (box12864_15_gram36_run0.bind (run row12864Orientation.signs 3 0xa47574657583)) = box12864_15_gram36_run32 := by decide +kernel

private theorem box12864_15_gram36_run : box12864_15_gram35_left.bind (run row12864Orientation.signs 35 0xa4757465758385735362324187b085b02130432070b8b0989076639570856085b0656043639250825362b05260525042324140314320508785b692b682b6759686b5b2654265) = box12864_15_gram36_run32 :=
  run_from_eq row12864Orientation.signs 32 3 0xa4757465758385735362324187b085b02130432070b8b0989076639570856085b0656043639250825362b05260525042324140314320508785b692b682b6759686b5b2654265 box12864_15_gram36_run0_eq (box12864_15_gram36_run32_eq)

def box12864_15_gram36 : Tree 12 := .close 35 0xa4757465758385735362324187b085b02130432070b8b0989076639570856085b0656043639250825362b05260525042324140314320508785b692b682b6759686b5b2654265
private theorem box12864_15_gram36_checked : box12864_15_gram36.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram35_left = true :=
  Tree.checkToFrom_close_eq box12864_15_gram36_run (by decide +kernel)

private def box12864_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram35_right.bind (run row12864Orientation.signs 15 0x312032b9b987b3879387218792b682b672b6b796879686b586959765b265))).map Grid.toRows)
private def box12864_15_gram37_run0 : Option (Grid 12) := box12864_15_gram37_run0Rows.map Grid.ofRows
private theorem box12864_15_gram37_run0_eq : (box12864_15_gram35_right.bind (run row12864Orientation.signs 15 0x312032b9b987b3879387218792b682b672b6b796879686b586959765b265)) = box12864_15_gram37_run0 := by decide +kernel

private theorem box12864_15_gram37_run : box12864_15_gram35_right.bind (run row12864Orientation.signs 15 0x312032b9b987b3879387218792b682b672b6b796879686b586959765b265) = box12864_15_gram37_run0 :=
  box12864_15_gram37_run0_eq

def box12864_15_gram37 : Tree 12 := .close 15 0x312032b9b987b3879387218792b682b672b6b796879686b586959765b265
private theorem box12864_15_gram37_checked : box12864_15_gram37.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram35_right = true :=
  Tree.checkToFrom_close_eq box12864_15_gram37_run (by decide +kernel)

def box12864_15_gram35 : Tree 12 := .split 6 0x9087749697b842b6b9645364 5 6 (116188620290904) box12864_15_gram36 box12864_15_gram37
private theorem box12864_15_gram35_checked : box12864_15_gram35.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram33_right = true :=
  Tree.checkToFrom_split_eq box12864_15_gram35_run box12864_15_gram35_left_eq box12864_15_gram35_right_eq box12864_15_gram36_checked box12864_15_gram37_checked

def box12864_15_gram33 : Tree 12 := .split 36 0x759697b8b95292b6b95292b6b952b38785b692b6b796b952403197b843b792b6b79686b5b95297b885b692b6b95292b6b79686b5b95297b885b692b6b79686b5b95285b692b6b265 4 6 (-52354182665582) box12864_15_gram34 box12864_15_gram35
private theorem box12864_15_gram33_checked : box12864_15_gram33.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram32_left = true :=
  Tree.checkToFrom_split_eq box12864_15_gram33_run box12864_15_gram33_left_eq box12864_15_gram33_right_eq box12864_15_gram34_checked box12864_15_gram35_checked

private def box12864_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram32_right.bind (run row12864Orientation.signs 3 0x879686959765))).map Grid.toRows)
private def box12864_15_gram38_run0 : Option (Grid 12) := box12864_15_gram38_run0Rows.map Grid.ofRows
private theorem box12864_15_gram38_run0_eq : (box12864_15_gram32_right.bind (run row12864Orientation.signs 3 0x879686959765)) = box12864_15_gram38_run0 := by decide +kernel

private theorem box12864_15_gram38_run : box12864_15_gram32_right.bind (run row12864Orientation.signs 3 0x879686959765) = box12864_15_gram38_run0 :=
  box12864_15_gram38_run0_eq

def box12864_15_gram38 : Tree 12 := .close 3 0x879686959765
private theorem box12864_15_gram38_checked : box12864_15_gram38.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box12864_15_gram38_run (by decide +kernel)

def box12864_15_gram32 : Tree 12 := .split 0 0x0 5 6 (130561887019912) box12864_15_gram33 box12864_15_gram38
private theorem box12864_15_gram32_checked : box12864_15_gram32.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram30_right = true :=
  Tree.checkToFrom_split_eq box12864_15_gram32_run box12864_15_gram32_left_eq box12864_15_gram32_right_eq box12864_15_gram33_checked box12864_15_gram38_checked

def box12864_15_gram30 : Tree 12 := .split 10 0x70838173403143b7b98763878796869597657465 4 6 (-74831993377562) box12864_15_gram31 box12864_15_gram32
theorem box12864_15_gram30_checked : box12864_15_gram30.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box12864_15_gram30_run box12864_15_gram30_left_eq box12864_15_gram30_right_eq box12864_15_gram31_checked box12864_15_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
