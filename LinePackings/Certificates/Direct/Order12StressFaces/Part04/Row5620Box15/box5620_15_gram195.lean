module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.Bounds

/-! # Gram checks for row 5620 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_15_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram139_right.bind (run row5620Orientation.signs 8 0x81308031813080318130803181308031806282918194))).map Grid.toRows)
private def box5620_15_gram195_run0 : Option (Grid 12) := box5620_15_gram195_run0Rows.map Grid.ofRows
private theorem box5620_15_gram195_run0_eq : (box5620_15_gram139_right.bind (run row5620Orientation.signs 8 0x81308031813080318130803181308031806282918194)) = box5620_15_gram195_run0 := by decide +kernel

private def box5620_15_gram195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram195_run0.bind (run row5620Orientation.signs 3 0x813080318130))).map Grid.toRows)
private def box5620_15_gram195_run8 : Option (Grid 12) := box5620_15_gram195_run8Rows.map Grid.ofRows
private theorem box5620_15_gram195_run8_eq : (box5620_15_gram195_run0.bind (run row5620Orientation.signs 3 0x813080318130)) = box5620_15_gram195_run8 := by decide +kernel

private theorem box5620_15_gram195_run : box5620_15_gram139_right.bind (run row5620Orientation.signs 11 0x81308031813080318130803181308031806282918194) = box5620_15_gram195_run8 :=
  run_from_eq row5620Orientation.signs 8 3 0x81308031813080318130803181308031806282918194 box5620_15_gram195_run0_eq (box5620_15_gram195_run8_eq)

private def box5620_15_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram195_run8 0 0 7 9 (-97309804089542) false).map Grid.toRows)
private def box5620_15_gram195_left : Option (Grid 12) := box5620_15_gram195_leftRows.map Grid.ofRows
private theorem box5620_15_gram195_left_eq : splitChild? row5620Orientation.signs box5620_15_gram195_run8 0 0 7 9 (-97309804089542) false = box5620_15_gram195_left := by decide +kernel

private def box5620_15_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram195_run8 0 0 7 9 (-97309804089542) true).map Grid.toRows)
private def box5620_15_gram195_right : Option (Grid 12) := box5620_15_gram195_rightRows.map Grid.ofRows
private theorem box5620_15_gram195_right_eq : splitChild? row5620Orientation.signs box5620_15_gram195_run8 0 0 7 9 (-97309804089542) true = box5620_15_gram195_right := by decide +kernel

private def box5620_15_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram195_left.bind (run row5620Orientation.signs 8 0x984282914291928198419821813021303210329692862194938442838062829142914381984181302130329692868062826198418031423081302130839632969286819440838062829198418031813083969286819480628291984180318130839692868194806282919841803142908130839681948062439182914091984190319173))).map Grid.toRows)
private def box5620_15_gram196_run0 : Option (Grid 12) := box5620_15_gram196_run0Rows.map Grid.ofRows
private theorem box5620_15_gram196_run0_eq : (box5620_15_gram195_left.bind (run row5620Orientation.signs 8 0x984282914291928198419821813021303210329692862194938442838062829142914381984181302130329692868062826198418031423081302130839632969286819440838062829198418031813083969286819480628291984180318130839692868194806282919841803142908130839681948062439182914091984190319173)) = box5620_15_gram196_run0 := by decide +kernel

private def box5620_15_gram196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram196_run0.bind (run row5620Orientation.signs 8 0x9842829142919281984198218130213032103296928621949384428380628291429143819841813021303296928680628261984180314230813021308396329692868194408380628291984180318130839692868194806282919841803181308396928681948062829198418031429081308396))).map Grid.toRows)
private def box5620_15_gram196_run8 : Option (Grid 12) := box5620_15_gram196_run8Rows.map Grid.ofRows
private theorem box5620_15_gram196_run8_eq : (box5620_15_gram196_run0.bind (run row5620Orientation.signs 8 0x9842829142919281984198218130213032103296928621949384428380628291429143819841813021303296928680628261984180314230813021308396329692868194408380628291984180318130839692868194806282919841803181308396928681948062829198418031429081308396)) = box5620_15_gram196_run8 := by decide +kernel

private def box5620_15_gram196_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram196_run8.bind (run row5620Orientation.signs 8 0x98428291429192819841982181302130321032969286219493844283806282914291438198418130213032969286806282619841803142308130213083963296928681944083806282919841803181308396928681948062829198418031813083969286))).map Grid.toRows)
private def box5620_15_gram196_run16 : Option (Grid 12) := box5620_15_gram196_run16Rows.map Grid.ofRows
private theorem box5620_15_gram196_run16_eq : (box5620_15_gram196_run8.bind (run row5620Orientation.signs 8 0x98428291429192819841982181302130321032969286219493844283806282914291438198418130213032969286806282619841803142308130213083963296928681944083806282919841803181308396928681948062829198418031813083969286)) = box5620_15_gram196_run16 := by decide +kernel

private def box5620_15_gram196_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram196_run16.bind (run row5620Orientation.signs 8 0x984282914291928198419821813021303210329692862194938442838062829142914381984181302130329692868062826198418031423081302130839632969286819440838062829198418031813083969286))).map Grid.toRows)
private def box5620_15_gram196_run24 : Option (Grid 12) := box5620_15_gram196_run24Rows.map Grid.ofRows
private theorem box5620_15_gram196_run24_eq : (box5620_15_gram196_run16.bind (run row5620Orientation.signs 8 0x984282914291928198419821813021303210329692862194938442838062829142914381984181302130329692868062826198418031423081302130839632969286819440838062829198418031813083969286)) = box5620_15_gram196_run24 := by decide +kernel

private def box5620_15_gram196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram196_run24.bind (run row5620Orientation.signs 8 0x9842829142919281984198218130213032103296928621949384428380628291429143819841813021303296928680628261984180314230813021308396329692868194))).map Grid.toRows)
private def box5620_15_gram196_run32 : Option (Grid 12) := box5620_15_gram196_run32Rows.map Grid.ofRows
private theorem box5620_15_gram196_run32_eq : (box5620_15_gram196_run24.bind (run row5620Orientation.signs 8 0x9842829142919281984198218130213032103296928621949384428380628291429143819841813021303296928680628261984180314230813021308396329692868194)) = box5620_15_gram196_run32 := by decide +kernel

private def box5620_15_gram196_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram196_run32.bind (run row5620Orientation.signs 8 0x98428291429192819841982181302130321032969286219493844283806282914291438198418130213032969286806282619841))).map Grid.toRows)
private def box5620_15_gram196_run40 : Option (Grid 12) := box5620_15_gram196_run40Rows.map Grid.ofRows
private theorem box5620_15_gram196_run40_eq : (box5620_15_gram196_run32.bind (run row5620Orientation.signs 8 0x98428291429192819841982181302130321032969286219493844283806282914291438198418130213032969286806282619841)) = box5620_15_gram196_run40 := by decide +kernel

private def box5620_15_gram196_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram196_run40.bind (run row5620Orientation.signs 8 0x984282914291928198419821813021303210329692862194938442838062829142914381))).map Grid.toRows)
private def box5620_15_gram196_run48 : Option (Grid 12) := box5620_15_gram196_run48Rows.map Grid.ofRows
private theorem box5620_15_gram196_run48_eq : (box5620_15_gram196_run40.bind (run row5620Orientation.signs 8 0x984282914291928198419821813021303210329692862194938442838062829142914381)) = box5620_15_gram196_run48 := by decide +kernel

private def box5620_15_gram196_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram196_run48.bind (run row5620Orientation.signs 8 0x9842829142919281984198218130213032103296))).map Grid.toRows)
private def box5620_15_gram196_run56 : Option (Grid 12) := box5620_15_gram196_run56Rows.map Grid.ofRows
private theorem box5620_15_gram196_run56_eq : (box5620_15_gram196_run48.bind (run row5620Orientation.signs 8 0x9842829142919281984198218130213032103296)) = box5620_15_gram196_run56 := by decide +kernel

private def box5620_15_gram196_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram196_run56.bind (run row5620Orientation.signs 2 0x98428291))).map Grid.toRows)
private def box5620_15_gram196_run64 : Option (Grid 12) := box5620_15_gram196_run64Rows.map Grid.ofRows
private theorem box5620_15_gram196_run64_eq : (box5620_15_gram196_run56.bind (run row5620Orientation.signs 2 0x98428291)) = box5620_15_gram196_run64 := by decide +kernel

private theorem box5620_15_gram196_run : box5620_15_gram195_left.bind (run row5620Orientation.signs 66 0x984282914291928198419821813021303210329692862194938442838062829142914381984181302130329692868062826198418031423081302130839632969286819440838062829198418031813083969286819480628291984180318130839692868194806282919841803142908130839681948062439182914091984190319173) = box5620_15_gram196_run64 :=
  run_from_eq row5620Orientation.signs 8 58 0x984282914291928198419821813021303210329692862194938442838062829142914381984181302130329692868062826198418031423081302130839632969286819440838062829198418031813083969286819480628291984180318130839692868194806282919841803142908130839681948062439182914091984190319173 box5620_15_gram196_run0_eq (run_from_eq row5620Orientation.signs 8 50 0x9842829142919281984198218130213032103296928621949384428380628291429143819841813021303296928680628261984180314230813021308396329692868194408380628291984180318130839692868194806282919841803181308396928681948062829198418031429081308396 box5620_15_gram196_run8_eq (run_from_eq row5620Orientation.signs 8 42 0x98428291429192819841982181302130321032969286219493844283806282914291438198418130213032969286806282619841803142308130213083963296928681944083806282919841803181308396928681948062829198418031813083969286 box5620_15_gram196_run16_eq (run_from_eq row5620Orientation.signs 8 34 0x984282914291928198419821813021303210329692862194938442838062829142914381984181302130329692868062826198418031423081302130839632969286819440838062829198418031813083969286 box5620_15_gram196_run24_eq (run_from_eq row5620Orientation.signs 8 26 0x9842829142919281984198218130213032103296928621949384428380628291429143819841813021303296928680628261984180314230813021308396329692868194 box5620_15_gram196_run32_eq (run_from_eq row5620Orientation.signs 8 18 0x98428291429192819841982181302130321032969286219493844283806282914291438198418130213032969286806282619841 box5620_15_gram196_run40_eq (run_from_eq row5620Orientation.signs 8 10 0x984282914291928198419821813021303210329692862194938442838062829142914381 box5620_15_gram196_run48_eq (run_from_eq row5620Orientation.signs 8 2 0x9842829142919281984198218130213032103296 box5620_15_gram196_run56_eq (box5620_15_gram196_run64_eq))))))))

def box5620_15_gram196 : Tree 12 := .close 66 0x984282914291928198419821813021303210329692862194938442838062829142914381984181302130329692868062826198418031423081302130839632969286819440838062829198418031813083969286819480628291984180318130839692868194806282919841803142908130839681948062439182914091984190319173
private theorem box5620_15_gram196_checked : box5620_15_gram196.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram195_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram196_run (by decide +kernel)

private def box5620_15_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram195_right.bind (run row5620Orientation.signs 3 0x429040919073))).map Grid.toRows)
private def box5620_15_gram197_run0 : Option (Grid 12) := box5620_15_gram197_run0Rows.map Grid.ofRows
private theorem box5620_15_gram197_run0_eq : (box5620_15_gram195_right.bind (run row5620Orientation.signs 3 0x429040919073)) = box5620_15_gram197_run0 := by decide +kernel

private theorem box5620_15_gram197_run : box5620_15_gram195_right.bind (run row5620Orientation.signs 3 0x429040919073) = box5620_15_gram197_run0 :=
  box5620_15_gram197_run0_eq

private def box5620_15_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram197_run0 0 0 3 9 (-150257105227325) false).map Grid.toRows)
private def box5620_15_gram197_left : Option (Grid 12) := box5620_15_gram197_leftRows.map Grid.ofRows
private theorem box5620_15_gram197_left_eq : splitChild? row5620Orientation.signs box5620_15_gram197_run0 0 0 3 9 (-150257105227325) false = box5620_15_gram197_left := by decide +kernel

private def box5620_15_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram197_run0 0 0 3 9 (-150257105227325) true).map Grid.toRows)
private def box5620_15_gram197_right : Option (Grid 12) := box5620_15_gram197_rightRows.map Grid.ofRows
private theorem box5620_15_gram197_right_eq : splitChild? row5620Orientation.signs box5620_15_gram197_run0 0 0 3 9 (-150257105227325) true = box5620_15_gram197_right := by decide +kernel

private def box5620_15_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram197_left.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_15_gram198_run0 : Option (Grid 12) := box5620_15_gram198_run0Rows.map Grid.ofRows
private theorem box5620_15_gram198_run0_eq : (box5620_15_gram197_left.bind (run row5620Orientation.signs 1 0x9031)) = box5620_15_gram198_run0 := by decide +kernel

private theorem box5620_15_gram198_run : box5620_15_gram197_left.bind (run row5620Orientation.signs 1 0x9031) = box5620_15_gram198_run0 :=
  box5620_15_gram198_run0_eq

def box5620_15_gram198 : Tree 12 := .close 1 0x9031
private theorem box5620_15_gram198_checked : box5620_15_gram198.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram197_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram198_run (by decide +kernel)

private def box5620_15_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram197_right.bind (run row5620Orientation.signs 8 0x3120329692862194428342918261984198218130213032108396329692868062829198418031813021303210839632969286819480628291984142308130806243918291213032969173))).map Grid.toRows)
private def box5620_15_gram199_run0 : Option (Grid 12) := box5620_15_gram199_run0Rows.map Grid.ofRows
private theorem box5620_15_gram199_run0_eq : (box5620_15_gram197_right.bind (run row5620Orientation.signs 8 0x3120329692862194428342918261984198218130213032108396329692868062829198418031813021303210839632969286819480628291984142308130806243918291213032969173)) = box5620_15_gram199_run0 := by decide +kernel

private def box5620_15_gram199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram199_run0.bind (run row5620Orientation.signs 8 0x31203296928621944283429182619841982181302130321083963296928680628291984180318130213032108396329692868194806282919841))).map Grid.toRows)
private def box5620_15_gram199_run8 : Option (Grid 12) := box5620_15_gram199_run8Rows.map Grid.ofRows
private theorem box5620_15_gram199_run8_eq : (box5620_15_gram199_run0.bind (run row5620Orientation.signs 8 0x31203296928621944283429182619841982181302130321083963296928680628291984180318130213032108396329692868194806282919841)) = box5620_15_gram199_run8 := by decide +kernel

private def box5620_15_gram199_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram199_run8.bind (run row5620Orientation.signs 8 0x312032969286219442834291826198419821813021303210839632969286806282919841803181302130))).map Grid.toRows)
private def box5620_15_gram199_run16 : Option (Grid 12) := box5620_15_gram199_run16Rows.map Grid.ofRows
private theorem box5620_15_gram199_run16_eq : (box5620_15_gram199_run8.bind (run row5620Orientation.signs 8 0x312032969286219442834291826198419821813021303210839632969286806282919841803181302130)) = box5620_15_gram199_run16 := by decide +kernel

private def box5620_15_gram199_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram199_run16.bind (run row5620Orientation.signs 8 0x3120329692862194428342918261984198218130213032108396))).map Grid.toRows)
private def box5620_15_gram199_run24 : Option (Grid 12) := box5620_15_gram199_run24Rows.map Grid.ofRows
private theorem box5620_15_gram199_run24_eq : (box5620_15_gram199_run16.bind (run row5620Orientation.signs 8 0x3120329692862194428342918261984198218130213032108396)) = box5620_15_gram199_run24 := by decide +kernel

private def box5620_15_gram199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram199_run24.bind (run row5620Orientation.signs 5 0x31203296928621944283))).map Grid.toRows)
private def box5620_15_gram199_run32 : Option (Grid 12) := box5620_15_gram199_run32Rows.map Grid.ofRows
private theorem box5620_15_gram199_run32_eq : (box5620_15_gram199_run24.bind (run row5620Orientation.signs 5 0x31203296928621944283)) = box5620_15_gram199_run32 := by decide +kernel

private theorem box5620_15_gram199_run : box5620_15_gram197_right.bind (run row5620Orientation.signs 37 0x3120329692862194428342918261984198218130213032108396329692868062829198418031813021303210839632969286819480628291984142308130806243918291213032969173) = box5620_15_gram199_run32 :=
  run_from_eq row5620Orientation.signs 8 29 0x3120329692862194428342918261984198218130213032108396329692868062829198418031813021303210839632969286819480628291984142308130806243918291213032969173 box5620_15_gram199_run0_eq (run_from_eq row5620Orientation.signs 8 21 0x31203296928621944283429182619841982181302130321083963296928680628291984180318130213032108396329692868194806282919841 box5620_15_gram199_run8_eq (run_from_eq row5620Orientation.signs 8 13 0x312032969286219442834291826198419821813021303210839632969286806282919841803181302130 box5620_15_gram199_run16_eq (run_from_eq row5620Orientation.signs 8 5 0x3120329692862194428342918261984198218130213032108396 box5620_15_gram199_run24_eq (box5620_15_gram199_run32_eq))))

def box5620_15_gram199 : Tree 12 := .close 37 0x3120329692862194428342918261984198218130213032108396329692868062829198418031813021303210839632969286819480628291984142308130806243918291213032969173
private theorem box5620_15_gram199_checked : box5620_15_gram199.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram197_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram199_run (by decide +kernel)

def box5620_15_gram197 : Tree 12 := .split 3 0x429040919073 3 9 (-150257105227325) box5620_15_gram198 box5620_15_gram199
private theorem box5620_15_gram197_checked : box5620_15_gram197.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram195_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram197_run box5620_15_gram197_left_eq box5620_15_gram197_right_eq box5620_15_gram198_checked box5620_15_gram199_checked

def box5620_15_gram195 : Tree 12 := .split 11 0x81308031813080318130803181308031806282918194 7 9 (-97309804089542) box5620_15_gram196 box5620_15_gram197
theorem box5620_15_gram195_checked : box5620_15_gram195.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram139_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram195_run box5620_15_gram195_left_eq box5620_15_gram195_right_eq box5620_15_gram196_checked box5620_15_gram197_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
