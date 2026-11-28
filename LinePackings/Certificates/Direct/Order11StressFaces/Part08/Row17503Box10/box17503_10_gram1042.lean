module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_10_gram1042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1002_right.bind (run row17503Orientation.signs 8 0x903191a49381a371a94191a891a4718387a1a981a031))).map Grid.toRows)
private def box17503_10_gram1042_run0 : Option (Grid 11) := box17503_10_gram1042_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1042_run0_eq : (box17503_10_gram1002_right.bind (run row17503Orientation.signs 8 0x903191a49381a371a94191a891a4718387a1a981a031)) = box17503_10_gram1042_run0 := by decide +kernel

private def box17503_10_gram1042_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1042_run0.bind (run row17503Orientation.signs 3 0x903191a49381))).map Grid.toRows)
private def box17503_10_gram1042_run8 : Option (Grid 11) := box17503_10_gram1042_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1042_run8_eq : (box17503_10_gram1042_run0.bind (run row17503Orientation.signs 3 0x903191a49381)) = box17503_10_gram1042_run8 := by decide +kernel

private theorem box17503_10_gram1042_run : box17503_10_gram1002_right.bind (run row17503Orientation.signs 11 0x903191a49381a371a94191a891a4718387a1a981a031) = box17503_10_gram1042_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x903191a49381a371a94191a891a4718387a1a981a031 box17503_10_gram1042_run0_eq (box17503_10_gram1042_run8_eq)

private def box17503_10_gram1042_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1042_run8 0 0 8 10 (-123794306852361) false).map Grid.toRows)
private def box17503_10_gram1042_left : Option (Grid 11) := box17503_10_gram1042_leftRows.map Grid.ofRows
private theorem box17503_10_gram1042_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1042_run8 0 0 8 10 (-123794306852361) false = box17503_10_gram1042_left := by decide +kernel

private def box17503_10_gram1042_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1042_run8 0 0 8 10 (-123794306852361) true).map Grid.toRows)
private def box17503_10_gram1042_right : Option (Grid 11) := box17503_10_gram1042_rightRows.map Grid.ofRows
private theorem box17503_10_gram1042_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1042_run8 0 0 8 10 (-123794306852361) true = box17503_10_gram1042_right := by decide +kernel

private def box17503_10_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1042_left.bind (run row17503Orientation.signs 8 0x906260526081867165719271903181a961a975a893a850a8519891a4a1946194508495a354a37183439197819381a081a9418031648081a953a891a886a791a487a184a140a1a981a081))).map Grid.toRows)
private def box17503_10_gram1043_run0 : Option (Grid 11) := box17503_10_gram1043_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1043_run0_eq : (box17503_10_gram1042_left.bind (run row17503Orientation.signs 8 0x906260526081867165719271903181a961a975a893a850a8519891a4a1946194508495a354a37183439197819381a081a9418031648081a953a891a886a791a487a184a140a1a981a081)) = box17503_10_gram1043_run0 := by decide +kernel

private def box17503_10_gram1043_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1043_run0.bind (run row17503Orientation.signs 8 0x906260526081867165719271903181a961a975a893a850a8519891a4a1946194508495a354a37183439197819381a081a9418031648081a953a8))).map Grid.toRows)
private def box17503_10_gram1043_run8 : Option (Grid 11) := box17503_10_gram1043_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1043_run8_eq : (box17503_10_gram1043_run0.bind (run row17503Orientation.signs 8 0x906260526081867165719271903181a961a975a893a850a8519891a4a1946194508495a354a37183439197819381a081a9418031648081a953a8)) = box17503_10_gram1043_run8 := by decide +kernel

private def box17503_10_gram1043_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1043_run8.bind (run row17503Orientation.signs 8 0x906260526081867165719271903181a961a975a893a850a8519891a4a1946194508495a354a371834391))).map Grid.toRows)
private def box17503_10_gram1043_run16 : Option (Grid 11) := box17503_10_gram1043_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1043_run16_eq : (box17503_10_gram1043_run8.bind (run row17503Orientation.signs 8 0x906260526081867165719271903181a961a975a893a850a8519891a4a1946194508495a354a371834391)) = box17503_10_gram1043_run16 := by decide +kernel

private def box17503_10_gram1043_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1043_run16.bind (run row17503Orientation.signs 8 0x906260526081867165719271903181a961a975a893a850a85198))).map Grid.toRows)
private def box17503_10_gram1043_run24 : Option (Grid 11) := box17503_10_gram1043_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1043_run24_eq : (box17503_10_gram1043_run16.bind (run row17503Orientation.signs 8 0x906260526081867165719271903181a961a975a893a850a85198)) = box17503_10_gram1043_run24 := by decide +kernel

private def box17503_10_gram1043_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1043_run24.bind (run row17503Orientation.signs 5 0x90626052608186716571))).map Grid.toRows)
private def box17503_10_gram1043_run32 : Option (Grid 11) := box17503_10_gram1043_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1043_run32_eq : (box17503_10_gram1043_run24.bind (run row17503Orientation.signs 5 0x90626052608186716571)) = box17503_10_gram1043_run32 := by decide +kernel

private theorem box17503_10_gram1043_run : box17503_10_gram1042_left.bind (run row17503Orientation.signs 37 0x906260526081867165719271903181a961a975a893a850a8519891a4a1946194508495a354a37183439197819381a081a9418031648081a953a891a886a791a487a184a140a1a981a081) = box17503_10_gram1043_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x906260526081867165719271903181a961a975a893a850a8519891a4a1946194508495a354a37183439197819381a081a9418031648081a953a891a886a791a487a184a140a1a981a081 box17503_10_gram1043_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x906260526081867165719271903181a961a975a893a850a8519891a4a1946194508495a354a37183439197819381a081a9418031648081a953a8 box17503_10_gram1043_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x906260526081867165719271903181a961a975a893a850a8519891a4a1946194508495a354a371834391 box17503_10_gram1043_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x906260526081867165719271903181a961a975a893a850a85198 box17503_10_gram1043_run24_eq (box17503_10_gram1043_run32_eq))))

def box17503_10_gram1043 : Tree 11 := .close 37 0x906260526081867165719271903181a961a975a893a850a8519891a4a1946194508495a354a37183439197819381a081a9418031648081a953a891a886a791a487a184a140a1a981a081
private theorem box17503_10_gram1043_checked : box17503_10_gram1043.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1042_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1043_run (by decide +kernel)

private def box17503_10_gram1044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1042_right.bind (run row17503Orientation.signs 4 0x51a453a891a851a8))).map Grid.toRows)
private def box17503_10_gram1044_run0 : Option (Grid 11) := box17503_10_gram1044_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1044_run0_eq : (box17503_10_gram1042_right.bind (run row17503Orientation.signs 4 0x51a453a891a851a8)) = box17503_10_gram1044_run0 := by decide +kernel

private theorem box17503_10_gram1044_run : box17503_10_gram1042_right.bind (run row17503Orientation.signs 4 0x51a453a891a851a8) = box17503_10_gram1044_run0 :=
  box17503_10_gram1044_run0_eq

private def box17503_10_gram1044_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1044_run0 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram1044_left : Option (Grid 11) := box17503_10_gram1044_leftRows.map Grid.ofRows
private theorem box17503_10_gram1044_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1044_run0 0 0 1 8 (126034387028458) false = box17503_10_gram1044_left := by decide +kernel

private def box17503_10_gram1044_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1044_run0 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram1044_right : Option (Grid 11) := box17503_10_gram1044_rightRows.map Grid.ofRows
private theorem box17503_10_gram1044_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1044_run0 0 0 1 8 (126034387028458) true = box17503_10_gram1044_right := by decide +kernel

private def box17503_10_gram1045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1044_left.bind (run row17503Orientation.signs 4 0x508354a1a0818031))).map Grid.toRows)
private def box17503_10_gram1045_run0 : Option (Grid 11) := box17503_10_gram1045_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1045_run0_eq : (box17503_10_gram1044_left.bind (run row17503Orientation.signs 4 0x508354a1a0818031)) = box17503_10_gram1045_run0 := by decide +kernel

private theorem box17503_10_gram1045_run : box17503_10_gram1044_left.bind (run row17503Orientation.signs 4 0x508354a1a0818031) = box17503_10_gram1045_run0 :=
  box17503_10_gram1045_run0_eq

private def box17503_10_gram1045_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1045_run0 0 0 1 10 (186420925855643) false).map Grid.toRows)
private def box17503_10_gram1045_left : Option (Grid 11) := box17503_10_gram1045_leftRows.map Grid.ofRows
private theorem box17503_10_gram1045_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1045_run0 0 0 1 10 (186420925855643) false = box17503_10_gram1045_left := by decide +kernel

private def box17503_10_gram1045_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1045_run0 0 0 1 10 (186420925855643) true).map Grid.toRows)
private def box17503_10_gram1045_right : Option (Grid 11) := box17503_10_gram1045_rightRows.map Grid.ofRows
private theorem box17503_10_gram1045_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1045_run0 0 0 1 10 (186420925855643) true = box17503_10_gram1045_right := by decide +kernel

private def box17503_10_gram1046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1045_left.bind (run row17503Orientation.signs 8 0x93818671619464808671619454a3849064804381908186716194605250a891a484a140a1a941a0316120))).map Grid.toRows)
private def box17503_10_gram1046_run0 : Option (Grid 11) := box17503_10_gram1046_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1046_run0_eq : (box17503_10_gram1045_left.bind (run row17503Orientation.signs 8 0x93818671619464808671619454a3849064804381908186716194605250a891a484a140a1a941a0316120)) = box17503_10_gram1046_run0 := by decide +kernel

private def box17503_10_gram1046_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1046_run0.bind (run row17503Orientation.signs 8 0x93818671619464808671619454a3849064804381908186716194))).map Grid.toRows)
private def box17503_10_gram1046_run8 : Option (Grid 11) := box17503_10_gram1046_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1046_run8_eq : (box17503_10_gram1046_run0.bind (run row17503Orientation.signs 8 0x93818671619464808671619454a3849064804381908186716194)) = box17503_10_gram1046_run8 := by decide +kernel

private def box17503_10_gram1046_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1046_run8.bind (run row17503Orientation.signs 5 0x93818671619464808671))).map Grid.toRows)
private def box17503_10_gram1046_run16 : Option (Grid 11) := box17503_10_gram1046_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1046_run16_eq : (box17503_10_gram1046_run8.bind (run row17503Orientation.signs 5 0x93818671619464808671)) = box17503_10_gram1046_run16 := by decide +kernel

private theorem box17503_10_gram1046_run : box17503_10_gram1045_left.bind (run row17503Orientation.signs 21 0x93818671619464808671619454a3849064804381908186716194605250a891a484a140a1a941a0316120) = box17503_10_gram1046_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x93818671619464808671619454a3849064804381908186716194605250a891a484a140a1a941a0316120 box17503_10_gram1046_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x93818671619464808671619454a3849064804381908186716194 box17503_10_gram1046_run8_eq (box17503_10_gram1046_run16_eq))

private def box17503_10_gram1046_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1046_run16 0 0 8 10 (-111268983051704) false).map Grid.toRows)
private def box17503_10_gram1046_left : Option (Grid 11) := box17503_10_gram1046_leftRows.map Grid.ofRows
private theorem box17503_10_gram1046_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1046_run16 0 0 8 10 (-111268983051704) false = box17503_10_gram1046_left := by decide +kernel

private def box17503_10_gram1046_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1046_run16 0 0 8 10 (-111268983051704) true).map Grid.toRows)
private def box17503_10_gram1046_right : Option (Grid 11) := box17503_10_gram1046_rightRows.map Grid.ofRows
private theorem box17503_10_gram1046_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1046_run16 0 0 8 10 (-111268983051704) true = box17503_10_gram1046_right := by decide +kernel

private def box17503_10_gram1047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1046_left.bind (run row17503Orientation.signs 8 0x543243818490819091803240431053a84296409691a4609454a39062605243819081a37192714251a94164802150652097a853a891a851a850a8519886a791a4608495a3718387a184a140a1a981a081))).map Grid.toRows)
private def box17503_10_gram1047_run0 : Option (Grid 11) := box17503_10_gram1047_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1047_run0_eq : (box17503_10_gram1046_left.bind (run row17503Orientation.signs 8 0x543243818490819091803240431053a84296409691a4609454a39062605243819081a37192714251a94164802150652097a853a891a851a850a8519886a791a4608495a3718387a184a140a1a981a081)) = box17503_10_gram1047_run0 := by decide +kernel

private def box17503_10_gram1047_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1047_run0.bind (run row17503Orientation.signs 8 0x543243818490819091803240431053a84296409691a4609454a39062605243819081a37192714251a94164802150652097a853a891a851a850a8519886a791a4))).map Grid.toRows)
private def box17503_10_gram1047_run8 : Option (Grid 11) := box17503_10_gram1047_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1047_run8_eq : (box17503_10_gram1047_run0.bind (run row17503Orientation.signs 8 0x543243818490819091803240431053a84296409691a4609454a39062605243819081a37192714251a94164802150652097a853a891a851a850a8519886a791a4)) = box17503_10_gram1047_run8 := by decide +kernel

private def box17503_10_gram1047_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1047_run8.bind (run row17503Orientation.signs 8 0x543243818490819091803240431053a84296409691a4609454a39062605243819081a37192714251a941648021506520))).map Grid.toRows)
private def box17503_10_gram1047_run16 : Option (Grid 11) := box17503_10_gram1047_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1047_run16_eq : (box17503_10_gram1047_run8.bind (run row17503Orientation.signs 8 0x543243818490819091803240431053a84296409691a4609454a39062605243819081a37192714251a941648021506520)) = box17503_10_gram1047_run16 := by decide +kernel

private def box17503_10_gram1047_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1047_run16.bind (run row17503Orientation.signs 8 0x543243818490819091803240431053a84296409691a4609454a3906260524381))).map Grid.toRows)
private def box17503_10_gram1047_run24 : Option (Grid 11) := box17503_10_gram1047_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1047_run24_eq : (box17503_10_gram1047_run16.bind (run row17503Orientation.signs 8 0x543243818490819091803240431053a84296409691a4609454a3906260524381)) = box17503_10_gram1047_run24 := by decide +kernel

private def box17503_10_gram1047_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1047_run24.bind (run row17503Orientation.signs 8 0x543243818490819091803240431053a8))).map Grid.toRows)
private def box17503_10_gram1047_run32 : Option (Grid 11) := box17503_10_gram1047_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1047_run32_eq : (box17503_10_gram1047_run24.bind (run row17503Orientation.signs 8 0x543243818490819091803240431053a8)) = box17503_10_gram1047_run32 := by decide +kernel

private theorem box17503_10_gram1047_run : box17503_10_gram1046_left.bind (run row17503Orientation.signs 40 0x543243818490819091803240431053a84296409691a4609454a39062605243819081a37192714251a94164802150652097a853a891a851a850a8519886a791a4608495a3718387a184a140a1a981a081) = box17503_10_gram1047_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x543243818490819091803240431053a84296409691a4609454a39062605243819081a37192714251a94164802150652097a853a891a851a850a8519886a791a4608495a3718387a184a140a1a981a081 box17503_10_gram1047_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x543243818490819091803240431053a84296409691a4609454a39062605243819081a37192714251a94164802150652097a853a891a851a850a8519886a791a4 box17503_10_gram1047_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x543243818490819091803240431053a84296409691a4609454a39062605243819081a37192714251a941648021506520 box17503_10_gram1047_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x543243818490819091803240431053a84296409691a4609454a3906260524381 box17503_10_gram1047_run24_eq (box17503_10_gram1047_run32_eq))))

def box17503_10_gram1047 : Tree 11 := .close 40 0x543243818490819091803240431053a84296409691a4609454a39062605243819081a37192714251a94164802150652097a853a891a851a850a8519886a791a4608495a3718387a184a140a1a981a081
private theorem box17503_10_gram1047_checked : box17503_10_gram1047.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1046_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1047_run (by decide +kernel)

private theorem box17503_10_gram1048_run : box17503_10_gram1046_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1046_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1046_right

private def box17503_10_gram1048_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1046_right 0 0 1 8 (113882409923818) false).map Grid.toRows)
private def box17503_10_gram1048_left : Option (Grid 11) := box17503_10_gram1048_leftRows.map Grid.ofRows
private theorem box17503_10_gram1048_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1046_right 0 0 1 8 (113882409923818) false = box17503_10_gram1048_left := by decide +kernel

private def box17503_10_gram1048_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1046_right 0 0 1 8 (113882409923818) true).map Grid.toRows)
private def box17503_10_gram1048_right : Option (Grid 11) := box17503_10_gram1048_rightRows.map Grid.ofRows
private theorem box17503_10_gram1048_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1046_right 0 0 1 8 (113882409923818) true = box17503_10_gram1048_right := by decide +kernel

private def box17503_10_gram1049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1048_left.bind (run row17503Orientation.signs 8 0x90626052908192712150652051a850a8519891a4608495a3a94384a19781a3814381a08140818031))).map Grid.toRows)
private def box17503_10_gram1049_run0 : Option (Grid 11) := box17503_10_gram1049_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1049_run0_eq : (box17503_10_gram1048_left.bind (run row17503Orientation.signs 8 0x90626052908192712150652051a850a8519891a4608495a3a94384a19781a3814381a08140818031)) = box17503_10_gram1049_run0 := by decide +kernel

private def box17503_10_gram1049_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1049_run0.bind (run row17503Orientation.signs 8 0x90626052908192712150652051a850a8519891a4608495a3))).map Grid.toRows)
private def box17503_10_gram1049_run8 : Option (Grid 11) := box17503_10_gram1049_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1049_run8_eq : (box17503_10_gram1049_run0.bind (run row17503Orientation.signs 8 0x90626052908192712150652051a850a8519891a4608495a3)) = box17503_10_gram1049_run8 := by decide +kernel

private def box17503_10_gram1049_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1049_run8.bind (run row17503Orientation.signs 4 0x9062605290819271))).map Grid.toRows)
private def box17503_10_gram1049_run16 : Option (Grid 11) := box17503_10_gram1049_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1049_run16_eq : (box17503_10_gram1049_run8.bind (run row17503Orientation.signs 4 0x9062605290819271)) = box17503_10_gram1049_run16 := by decide +kernel

private theorem box17503_10_gram1049_run : box17503_10_gram1048_left.bind (run row17503Orientation.signs 20 0x90626052908192712150652051a850a8519891a4608495a3a94384a19781a3814381a08140818031) = box17503_10_gram1049_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x90626052908192712150652051a850a8519891a4608495a3a94384a19781a3814381a08140818031 box17503_10_gram1049_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x90626052908192712150652051a850a8519891a4608495a3 box17503_10_gram1049_run8_eq (box17503_10_gram1049_run16_eq))

def box17503_10_gram1049 : Tree 11 := .close 20 0x90626052908192712150652051a850a8519891a4608495a3a94384a19781a3814381a08140818031
private theorem box17503_10_gram1049_checked : box17503_10_gram1049.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1048_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1049_run (by decide +kernel)

private def box17503_10_gram1050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1048_right.bind (run row17503Orientation.signs 8 0x90626052908192712150652091a851a850a891a4608484a140a1a9819781a08186718031))).map Grid.toRows)
private def box17503_10_gram1050_run0 : Option (Grid 11) := box17503_10_gram1050_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1050_run0_eq : (box17503_10_gram1048_right.bind (run row17503Orientation.signs 8 0x90626052908192712150652091a851a850a891a4608484a140a1a9819781a08186718031)) = box17503_10_gram1050_run0 := by decide +kernel

private def box17503_10_gram1050_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1050_run0.bind (run row17503Orientation.signs 8 0x90626052908192712150652091a851a850a891a4))).map Grid.toRows)
private def box17503_10_gram1050_run8 : Option (Grid 11) := box17503_10_gram1050_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1050_run8_eq : (box17503_10_gram1050_run0.bind (run row17503Orientation.signs 8 0x90626052908192712150652091a851a850a891a4)) = box17503_10_gram1050_run8 := by decide +kernel

private def box17503_10_gram1050_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1050_run8.bind (run row17503Orientation.signs 2 0x90626052))).map Grid.toRows)
private def box17503_10_gram1050_run16 : Option (Grid 11) := box17503_10_gram1050_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1050_run16_eq : (box17503_10_gram1050_run8.bind (run row17503Orientation.signs 2 0x90626052)) = box17503_10_gram1050_run16 := by decide +kernel

private theorem box17503_10_gram1050_run : box17503_10_gram1048_right.bind (run row17503Orientation.signs 18 0x90626052908192712150652091a851a850a891a4608484a140a1a9819781a08186718031) = box17503_10_gram1050_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x90626052908192712150652091a851a850a891a4608484a140a1a9819781a08186718031 box17503_10_gram1050_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x90626052908192712150652091a851a850a891a4 box17503_10_gram1050_run8_eq (box17503_10_gram1050_run16_eq))

def box17503_10_gram1050 : Tree 11 := .close 18 0x90626052908192712150652091a851a850a891a4608484a140a1a9819781a08186718031
private theorem box17503_10_gram1050_checked : box17503_10_gram1050.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1048_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1050_run (by decide +kernel)

def box17503_10_gram1048 : Tree 11 := .split 0 0x0 1 8 (113882409923818) box17503_10_gram1049 box17503_10_gram1050
private theorem box17503_10_gram1048_checked : box17503_10_gram1048.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1046_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1048_run box17503_10_gram1048_left_eq box17503_10_gram1048_right_eq box17503_10_gram1049_checked box17503_10_gram1050_checked

def box17503_10_gram1046 : Tree 11 := .split 21 0x93818671619464808671619454a3849064804381908186716194605250a891a484a140a1a941a0316120 8 10 (-111268983051704) box17503_10_gram1047 box17503_10_gram1048
private theorem box17503_10_gram1046_checked : box17503_10_gram1046.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1045_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1046_run box17503_10_gram1046_left_eq box17503_10_gram1046_right_eq box17503_10_gram1047_checked box17503_10_gram1048_checked

private def box17503_10_gram1051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1045_right.bind (run row17503Orientation.signs 8 0x2096609492a3a2539062605293819081a37192716480a250652053a891a850a886a791a4608497837183867387a184a140a1a981a081a371a031))).map Grid.toRows)
private def box17503_10_gram1051_run0 : Option (Grid 11) := box17503_10_gram1051_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1051_run0_eq : (box17503_10_gram1045_right.bind (run row17503Orientation.signs 8 0x2096609492a3a2539062605293819081a37192716480a250652053a891a850a886a791a4608497837183867387a184a140a1a981a081a371a031)) = box17503_10_gram1051_run0 := by decide +kernel

private def box17503_10_gram1051_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1051_run0.bind (run row17503Orientation.signs 8 0x2096609492a3a2539062605293819081a37192716480a250652053a891a850a886a791a4608497837183))).map Grid.toRows)
private def box17503_10_gram1051_run8 : Option (Grid 11) := box17503_10_gram1051_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1051_run8_eq : (box17503_10_gram1051_run0.bind (run row17503Orientation.signs 8 0x2096609492a3a2539062605293819081a37192716480a250652053a891a850a886a791a4608497837183)) = box17503_10_gram1051_run8 := by decide +kernel

private def box17503_10_gram1051_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1051_run8.bind (run row17503Orientation.signs 8 0x2096609492a3a2539062605293819081a37192716480a2506520))).map Grid.toRows)
private def box17503_10_gram1051_run16 : Option (Grid 11) := box17503_10_gram1051_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1051_run16_eq : (box17503_10_gram1051_run8.bind (run row17503Orientation.signs 8 0x2096609492a3a2539062605293819081a37192716480a2506520)) = box17503_10_gram1051_run16 := by decide +kernel

private def box17503_10_gram1051_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1051_run16.bind (run row17503Orientation.signs 5 0x2096609492a3a2539062))).map Grid.toRows)
private def box17503_10_gram1051_run24 : Option (Grid 11) := box17503_10_gram1051_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1051_run24_eq : (box17503_10_gram1051_run16.bind (run row17503Orientation.signs 5 0x2096609492a3a2539062)) = box17503_10_gram1051_run24 := by decide +kernel

private theorem box17503_10_gram1051_run : box17503_10_gram1045_right.bind (run row17503Orientation.signs 29 0x2096609492a3a2539062605293819081a37192716480a250652053a891a850a886a791a4608497837183867387a184a140a1a981a081a371a031) = box17503_10_gram1051_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x2096609492a3a2539062605293819081a37192716480a250652053a891a850a886a791a4608497837183867387a184a140a1a981a081a371a031 box17503_10_gram1051_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x2096609492a3a2539062605293819081a37192716480a250652053a891a850a886a791a4608497837183 box17503_10_gram1051_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x2096609492a3a2539062605293819081a37192716480a2506520 box17503_10_gram1051_run16_eq (box17503_10_gram1051_run24_eq)))

def box17503_10_gram1051 : Tree 11 := .close 29 0x2096609492a3a2539062605293819081a37192716480a250652053a891a850a886a791a4608497837183867387a184a140a1a981a081a371a031
private theorem box17503_10_gram1051_checked : box17503_10_gram1051.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1045_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1051_run (by decide +kernel)

def box17503_10_gram1045 : Tree 11 := .split 4 0x508354a1a0818031 1 10 (186420925855643) box17503_10_gram1046 box17503_10_gram1051
private theorem box17503_10_gram1045_checked : box17503_10_gram1045.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1044_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1045_run box17503_10_gram1045_left_eq box17503_10_gram1045_right_eq box17503_10_gram1046_checked box17503_10_gram1051_checked

private def box17503_10_gram1052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1044_right.bind (run row17503Orientation.signs 8 0x906260526081657192719031215061a8519891a46194608495a397819381a941648075a891a850a886a791a450a4718387a184a154a140a1a981a0818031))).map Grid.toRows)
private def box17503_10_gram1052_run0 : Option (Grid 11) := box17503_10_gram1052_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1052_run0_eq : (box17503_10_gram1044_right.bind (run row17503Orientation.signs 8 0x906260526081657192719031215061a8519891a46194608495a397819381a941648075a891a850a886a791a450a4718387a184a154a140a1a981a0818031)) = box17503_10_gram1052_run0 := by decide +kernel

private def box17503_10_gram1052_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1052_run0.bind (run row17503Orientation.signs 8 0x906260526081657192719031215061a8519891a46194608495a397819381a941648075a891a850a886a791a450a4))).map Grid.toRows)
private def box17503_10_gram1052_run8 : Option (Grid 11) := box17503_10_gram1052_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1052_run8_eq : (box17503_10_gram1052_run0.bind (run row17503Orientation.signs 8 0x906260526081657192719031215061a8519891a46194608495a397819381a941648075a891a850a886a791a450a4)) = box17503_10_gram1052_run8 := by decide +kernel

private def box17503_10_gram1052_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1052_run8.bind (run row17503Orientation.signs 8 0x906260526081657192719031215061a8519891a46194608495a397819381))).map Grid.toRows)
private def box17503_10_gram1052_run16 : Option (Grid 11) := box17503_10_gram1052_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1052_run16_eq : (box17503_10_gram1052_run8.bind (run row17503Orientation.signs 8 0x906260526081657192719031215061a8519891a46194608495a397819381)) = box17503_10_gram1052_run16 := by decide +kernel

private def box17503_10_gram1052_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1052_run16.bind (run row17503Orientation.signs 7 0x9062605260816571927190312150))).map Grid.toRows)
private def box17503_10_gram1052_run24 : Option (Grid 11) := box17503_10_gram1052_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1052_run24_eq : (box17503_10_gram1052_run16.bind (run row17503Orientation.signs 7 0x9062605260816571927190312150)) = box17503_10_gram1052_run24 := by decide +kernel

private theorem box17503_10_gram1052_run : box17503_10_gram1044_right.bind (run row17503Orientation.signs 31 0x906260526081657192719031215061a8519891a46194608495a397819381a941648075a891a850a886a791a450a4718387a184a154a140a1a981a0818031) = box17503_10_gram1052_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x906260526081657192719031215061a8519891a46194608495a397819381a941648075a891a850a886a791a450a4718387a184a154a140a1a981a0818031 box17503_10_gram1052_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x906260526081657192719031215061a8519891a46194608495a397819381a941648075a891a850a886a791a450a4 box17503_10_gram1052_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x906260526081657192719031215061a8519891a46194608495a397819381 box17503_10_gram1052_run16_eq (box17503_10_gram1052_run24_eq)))

def box17503_10_gram1052 : Tree 11 := .close 31 0x906260526081657192719031215061a8519891a46194608495a397819381a941648075a891a850a886a791a450a4718387a184a154a140a1a981a0818031
private theorem box17503_10_gram1052_checked : box17503_10_gram1052.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1044_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1052_run (by decide +kernel)

def box17503_10_gram1044 : Tree 11 := .split 4 0x51a453a891a851a8 1 8 (126034387028458) box17503_10_gram1045 box17503_10_gram1052
private theorem box17503_10_gram1044_checked : box17503_10_gram1044.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1042_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1044_run box17503_10_gram1044_left_eq box17503_10_gram1044_right_eq box17503_10_gram1045_checked box17503_10_gram1052_checked

def box17503_10_gram1042 : Tree 11 := .split 11 0x903191a49381a371a94191a891a4718387a1a981a031 8 10 (-123794306852361) box17503_10_gram1043 box17503_10_gram1044
theorem box17503_10_gram1042_checked : box17503_10_gram1042.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1002_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1042_run box17503_10_gram1042_left_eq box17503_10_gram1042_right_eq box17503_10_gram1043_checked box17503_10_gram1044_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
