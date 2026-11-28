module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.Bounds

/-! # Gram checks for row 12112 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_10_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram489_right.bind (run row12112Orientation.signs 17 0x21304210321021303210213032102130321021303210213061203210425372302130))).map Grid.toRows)
private def box12112_10_gram533_run0 : Option (Grid 12) := box12112_10_gram533_run0Rows.map Grid.ofRows
private theorem box12112_10_gram533_run0_eq : (box12112_10_gram489_right.bind (run row12112Orientation.signs 17 0x21304210321021303210213032102130321021303210213061203210425372302130)) = box12112_10_gram533_run0 := by decide +kernel

private theorem box12112_10_gram533_run : box12112_10_gram489_right.bind (run row12112Orientation.signs 17 0x21304210321021303210213032102130321021303210213061203210425372302130) = box12112_10_gram533_run0 :=
  box12112_10_gram533_run0_eq

private def box12112_10_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram533_run0 0 0 3 6 (61559657458800) false).map Grid.toRows)
private def box12112_10_gram533_left : Option (Grid 12) := box12112_10_gram533_leftRows.map Grid.ofRows
private theorem box12112_10_gram533_left_eq : splitChild? row12112Orientation.signs box12112_10_gram533_run0 0 0 3 6 (61559657458800) false = box12112_10_gram533_left := by decide +kernel

private def box12112_10_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram533_run0 0 0 3 6 (61559657458800) true).map Grid.toRows)
private def box12112_10_gram533_right : Option (Grid 12) := box12112_10_gram533_rightRows.map Grid.ofRows
private theorem box12112_10_gram533_right_eq : splitChild? row12112Orientation.signs box12112_10_gram533_run0 0 0 3 6 (61559657458800) true = box12112_10_gram533_right := by decide +kernel

private def box12112_10_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram533_left.bind (run row12112Orientation.signs 6 0x513251205063865265326032))).map Grid.toRows)
private def box12112_10_gram534_run0 : Option (Grid 12) := box12112_10_gram534_run0Rows.map Grid.ofRows
private theorem box12112_10_gram534_run0_eq : (box12112_10_gram533_left.bind (run row12112Orientation.signs 6 0x513251205063865265326032)) = box12112_10_gram534_run0 := by decide +kernel

private theorem box12112_10_gram534_run : box12112_10_gram533_left.bind (run row12112Orientation.signs 6 0x513251205063865265326032) = box12112_10_gram534_run0 :=
  box12112_10_gram534_run0_eq

private def box12112_10_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram534_run0 0 0 2 8 (-65692610834926) false).map Grid.toRows)
private def box12112_10_gram534_left : Option (Grid 12) := box12112_10_gram534_leftRows.map Grid.ofRows
private theorem box12112_10_gram534_left_eq : splitChild? row12112Orientation.signs box12112_10_gram534_run0 0 0 2 8 (-65692610834926) false = box12112_10_gram534_left := by decide +kernel

private def box12112_10_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram534_run0 0 0 2 8 (-65692610834926) true).map Grid.toRows)
private def box12112_10_gram534_right : Option (Grid 12) := box12112_10_gram534_rightRows.map Grid.ofRows
private theorem box12112_10_gram534_right_eq : splitChild? row12112Orientation.signs box12112_10_gram534_run0 0 0 2 8 (-65692610834926) true = box12112_10_gram534_right := by decide +kernel

private def box12112_10_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram534_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_10_gram535_run0 : Option (Grid 12) := box12112_10_gram535_run0Rows.map Grid.ofRows
private theorem box12112_10_gram535_run0_eq : (box12112_10_gram534_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_10_gram535_run0 := by decide +kernel

private theorem box12112_10_gram535_run : box12112_10_gram534_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_10_gram535_run0 :=
  box12112_10_gram535_run0_eq

private def box12112_10_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram535_run0 0 0 3 6 (37516303597493) false).map Grid.toRows)
private def box12112_10_gram535_left : Option (Grid 12) := box12112_10_gram535_leftRows.map Grid.ofRows
private theorem box12112_10_gram535_left_eq : splitChild? row12112Orientation.signs box12112_10_gram535_run0 0 0 3 6 (37516303597493) false = box12112_10_gram535_left := by decide +kernel

private def box12112_10_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram535_run0 0 0 3 6 (37516303597493) true).map Grid.toRows)
private def box12112_10_gram535_right : Option (Grid 12) := box12112_10_gram535_rightRows.map Grid.ofRows
private theorem box12112_10_gram535_right_eq : splitChild? row12112Orientation.signs box12112_10_gram535_run0 0 0 3 6 (37516303597493) true = box12112_10_gram535_right := by decide +kernel

private def box12112_10_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram535_left.bind (run row12112Orientation.signs 5 0xb263b162613260326130))).map Grid.toRows)
private def box12112_10_gram536_run0 : Option (Grid 12) := box12112_10_gram536_run0Rows.map Grid.ofRows
private theorem box12112_10_gram536_run0_eq : (box12112_10_gram535_left.bind (run row12112Orientation.signs 5 0xb263b162613260326130)) = box12112_10_gram536_run0 := by decide +kernel

private theorem box12112_10_gram536_run : box12112_10_gram535_left.bind (run row12112Orientation.signs 5 0xb263b162613260326130) = box12112_10_gram536_run0 :=
  box12112_10_gram536_run0_eq

private def box12112_10_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram536_run0 0 0 2 8 (-89047139133546) false).map Grid.toRows)
private def box12112_10_gram536_left : Option (Grid 12) := box12112_10_gram536_leftRows.map Grid.ofRows
private theorem box12112_10_gram536_left_eq : splitChild? row12112Orientation.signs box12112_10_gram536_run0 0 0 2 8 (-89047139133546) false = box12112_10_gram536_left := by decide +kernel

private def box12112_10_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram536_run0 0 0 2 8 (-89047139133546) true).map Grid.toRows)
private def box12112_10_gram536_right : Option (Grid 12) := box12112_10_gram536_rightRows.map Grid.ofRows
private theorem box12112_10_gram536_right_eq : splitChild? row12112Orientation.signs box12112_10_gram536_run0 0 0 2 8 (-89047139133546) true = box12112_10_gram536_right := by decide +kernel

private def box12112_10_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram536_left.bind (run row12112Orientation.signs 2 0x72838132))).map Grid.toRows)
private def box12112_10_gram537_run0 : Option (Grid 12) := box12112_10_gram537_run0Rows.map Grid.ofRows
private theorem box12112_10_gram537_run0_eq : (box12112_10_gram536_left.bind (run row12112Orientation.signs 2 0x72838132)) = box12112_10_gram537_run0 := by decide +kernel

private theorem box12112_10_gram537_run : box12112_10_gram536_left.bind (run row12112Orientation.signs 2 0x72838132) = box12112_10_gram537_run0 :=
  box12112_10_gram537_run0_eq

private def box12112_10_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram537_run0 0 0 3 6 (25494626666839) false).map Grid.toRows)
private def box12112_10_gram537_left : Option (Grid 12) := box12112_10_gram537_leftRows.map Grid.ofRows
private theorem box12112_10_gram537_left_eq : splitChild? row12112Orientation.signs box12112_10_gram537_run0 0 0 3 6 (25494626666839) false = box12112_10_gram537_left := by decide +kernel

private def box12112_10_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram537_run0 0 0 3 6 (25494626666839) true).map Grid.toRows)
private def box12112_10_gram537_right : Option (Grid 12) := box12112_10_gram537_rightRows.map Grid.ofRows
private theorem box12112_10_gram537_right_eq : splitChild? row12112Orientation.signs box12112_10_gram537_run0 0 0 3 6 (25494626666839) true = box12112_10_gram537_right := by decide +kernel

private def box12112_10_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram537_left.bind (run row12112Orientation.signs 32 0xb26372638063b3727683b2637263b372907186907683b2638063b37271328690b263b372b26372638063b37290717683b263b37271328690b26372638063b3767683869080638690806390718690706390717683918370639362906286327632653261326032))).map Grid.toRows)
private def box12112_10_gram538_run0 : Option (Grid 12) := box12112_10_gram538_run0Rows.map Grid.ofRows
private theorem box12112_10_gram538_run0_eq : (box12112_10_gram537_left.bind (run row12112Orientation.signs 32 0xb26372638063b3727683b2637263b372907186907683b2638063b37271328690b263b372b26372638063b37290717683b263b37271328690b26372638063b3767683869080638690806390718690706390717683918370639362906286327632653261326032)) = box12112_10_gram538_run0 := by decide +kernel

private def box12112_10_gram538_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram538_run0.bind (run row12112Orientation.signs 19 0xb26372638063b3727683b2637263b372907186907683b2638063b37271328690b263b372b263))).map Grid.toRows)
private def box12112_10_gram538_run32 : Option (Grid 12) := box12112_10_gram538_run32Rows.map Grid.ofRows
private theorem box12112_10_gram538_run32_eq : (box12112_10_gram538_run0.bind (run row12112Orientation.signs 19 0xb26372638063b3727683b2637263b372907186907683b2638063b37271328690b263b372b263)) = box12112_10_gram538_run32 := by decide +kernel

private theorem box12112_10_gram538_run : box12112_10_gram537_left.bind (run row12112Orientation.signs 51 0xb26372638063b3727683b2637263b372907186907683b2638063b37271328690b263b372b26372638063b37290717683b263b37271328690b26372638063b3767683869080638690806390718690706390717683918370639362906286327632653261326032) = box12112_10_gram538_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0xb26372638063b3727683b2637263b372907186907683b2638063b37271328690b263b372b26372638063b37290717683b263b37271328690b26372638063b3767683869080638690806390718690706390717683918370639362906286327632653261326032 box12112_10_gram538_run0_eq (box12112_10_gram538_run32_eq)

private def box12112_10_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram538_run32 0 0 2 8 (-100724403282856) false).map Grid.toRows)
private def box12112_10_gram538_left : Option (Grid 12) := box12112_10_gram538_leftRows.map Grid.ofRows
private theorem box12112_10_gram538_left_eq : splitChild? row12112Orientation.signs box12112_10_gram538_run32 0 0 2 8 (-100724403282856) false = box12112_10_gram538_left := by decide +kernel

private def box12112_10_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram538_run32 0 0 2 8 (-100724403282856) true).map Grid.toRows)
private def box12112_10_gram538_right : Option (Grid 12) := box12112_10_gram538_rightRows.map Grid.ofRows
private theorem box12112_10_gram538_right_eq : splitChild? row12112Orientation.signs box12112_10_gram538_run32 0 0 2 8 (-100724403282856) true = box12112_10_gram538_right := by decide +kernel

private def box12112_10_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram538_left.bind (run row12112Orientation.signs 30 0x816464838463816364536582849143918690619890868193918381638063869293829082936292719071902192867283918371838632813286908130))).map Grid.toRows)
private def box12112_10_gram539_run0 : Option (Grid 12) := box12112_10_gram539_run0Rows.map Grid.ofRows
private theorem box12112_10_gram539_run0_eq : (box12112_10_gram538_left.bind (run row12112Orientation.signs 30 0x816464838463816364536582849143918690619890868193918381638063869293829082936292719071902192867283918371838632813286908130)) = box12112_10_gram539_run0 := by decide +kernel

private theorem box12112_10_gram539_run : box12112_10_gram538_left.bind (run row12112Orientation.signs 30 0x816464838463816364536582849143918690619890868193918381638063869293829082936292719071902192867283918371838632813286908130) = box12112_10_gram539_run0 :=
  box12112_10_gram539_run0_eq

def box12112_10_gram539 : Tree 12 := .close 30 0x816464838463816364536582849143918690619890868193918381638063869293829082936292719071902192867283918371838632813286908130
private theorem box12112_10_gram539_checked : box12112_10_gram539.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram538_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram539_run (by decide +kernel)

private def box12112_10_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram538_right.bind (run row12112Orientation.signs 19 0x21b7b1a5b563b263b372a194728391837183b263658253825182b37293628632813292718130))).map Grid.toRows)
private def box12112_10_gram540_run0 : Option (Grid 12) := box12112_10_gram540_run0Rows.map Grid.ofRows
private theorem box12112_10_gram540_run0_eq : (box12112_10_gram538_right.bind (run row12112Orientation.signs 19 0x21b7b1a5b563b263b372a194728391837183b263658253825182b37293628632813292718130)) = box12112_10_gram540_run0 := by decide +kernel

private theorem box12112_10_gram540_run : box12112_10_gram538_right.bind (run row12112Orientation.signs 19 0x21b7b1a5b563b263b372a194728391837183b263658253825182b37293628632813292718130) = box12112_10_gram540_run0 :=
  box12112_10_gram540_run0_eq

def box12112_10_gram540 : Tree 12 := .close 19 0x21b7b1a5b563b263b372a194728391837183b263658253825182b37293628632813292718130
private theorem box12112_10_gram540_checked : box12112_10_gram540.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram538_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram540_run (by decide +kernel)

def box12112_10_gram538 : Tree 12 := .split 51 0xb26372638063b3727683b2637263b372907186907683b2638063b37271328690b263b372b26372638063b37290717683b263b37271328690b26372638063b3767683869080638690806390718690706390717683918370639362906286327632653261326032 2 8 (-100724403282856) box12112_10_gram539 box12112_10_gram540
private theorem box12112_10_gram538_checked : box12112_10_gram538.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram537_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram538_run box12112_10_gram538_left_eq box12112_10_gram538_right_eq box12112_10_gram539_checked box12112_10_gram540_checked

private def box12112_10_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram537_right.bind (run row12112Orientation.signs 21 0xb2637263b3727683b26372638690b3767683806386908063869090717063768391839362906261326032))).map Grid.toRows)
private def box12112_10_gram541_run0 : Option (Grid 12) := box12112_10_gram541_run0Rows.map Grid.ofRows
private theorem box12112_10_gram541_run0_eq : (box12112_10_gram537_right.bind (run row12112Orientation.signs 21 0xb2637263b3727683b26372638690b3767683806386908063869090717063768391839362906261326032)) = box12112_10_gram541_run0 := by decide +kernel

private theorem box12112_10_gram541_run : box12112_10_gram537_right.bind (run row12112Orientation.signs 21 0xb2637263b3727683b26372638690b3767683806386908063869090717063768391839362906261326032) = box12112_10_gram541_run0 :=
  box12112_10_gram541_run0_eq

private def box12112_10_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram541_run0 0 0 2 8 (-100724403282856) false).map Grid.toRows)
private def box12112_10_gram541_left : Option (Grid 12) := box12112_10_gram541_leftRows.map Grid.ofRows
private theorem box12112_10_gram541_left_eq : splitChild? row12112Orientation.signs box12112_10_gram541_run0 0 0 2 8 (-100724403282856) false = box12112_10_gram541_left := by decide +kernel

private def box12112_10_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram541_run0 0 0 2 8 (-100724403282856) true).map Grid.toRows)
private def box12112_10_gram541_right : Option (Grid 12) := box12112_10_gram541_rightRows.map Grid.ofRows
private theorem box12112_10_gram541_right_eq : splitChild? row12112Orientation.signs box12112_10_gram541_run0 0 0 2 8 (-100724403282856) true = box12112_10_gram541_right := by decide +kernel

private def box12112_10_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram541_left.bind (run row12112Orientation.signs 30 0x619464324321421042969286403186906480806343919071403186909183706393627132439192719071813076837283918380639362863281329271))).map Grid.toRows)
private def box12112_10_gram542_run0 : Option (Grid 12) := box12112_10_gram542_run0Rows.map Grid.ofRows
private theorem box12112_10_gram542_run0_eq : (box12112_10_gram541_left.bind (run row12112Orientation.signs 30 0x619464324321421042969286403186906480806343919071403186909183706393627132439192719071813076837283918380639362863281329271)) = box12112_10_gram542_run0 := by decide +kernel

private theorem box12112_10_gram542_run : box12112_10_gram541_left.bind (run row12112Orientation.signs 30 0x619464324321421042969286403186906480806343919071403186909183706393627132439192719071813076837283918380639362863281329271) = box12112_10_gram542_run0 :=
  box12112_10_gram542_run0_eq

def box12112_10_gram542 : Tree 12 := .close 30 0x619464324321421042969286403186906480806343919071403186909183706393627132439192719071813076837283918380639362863281329271
private theorem box12112_10_gram542_checked : box12112_10_gram542.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram541_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram542_run (by decide +kernel)

private def box12112_10_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram541_right.bind (run row12112Orientation.signs 18 0x21b7b1a5a1947183b563b26391825182b3726532813281307283b26380635382b3728632))).map Grid.toRows)
private def box12112_10_gram543_run0 : Option (Grid 12) := box12112_10_gram543_run0Rows.map Grid.ofRows
private theorem box12112_10_gram543_run0_eq : (box12112_10_gram541_right.bind (run row12112Orientation.signs 18 0x21b7b1a5a1947183b563b26391825182b3726532813281307283b26380635382b3728632)) = box12112_10_gram543_run0 := by decide +kernel

private theorem box12112_10_gram543_run : box12112_10_gram541_right.bind (run row12112Orientation.signs 18 0x21b7b1a5a1947183b563b26391825182b3726532813281307283b26380635382b3728632) = box12112_10_gram543_run0 :=
  box12112_10_gram543_run0_eq

def box12112_10_gram543 : Tree 12 := .close 18 0x21b7b1a5a1947183b563b26391825182b3726532813281307283b26380635382b3728632
private theorem box12112_10_gram543_checked : box12112_10_gram543.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram541_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram543_run (by decide +kernel)

def box12112_10_gram541 : Tree 12 := .split 21 0xb2637263b3727683b26372638690b3767683806386908063869090717063768391839362906261326032 2 8 (-100724403282856) box12112_10_gram542 box12112_10_gram543
private theorem box12112_10_gram541_checked : box12112_10_gram541.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram537_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram541_run box12112_10_gram541_left_eq box12112_10_gram541_right_eq box12112_10_gram542_checked box12112_10_gram543_checked

def box12112_10_gram537 : Tree 12 := .split 2 0x72838132 3 6 (25494626666839) box12112_10_gram538 box12112_10_gram541
private theorem box12112_10_gram537_checked : box12112_10_gram537.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram536_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram537_run box12112_10_gram537_left_eq box12112_10_gram537_right_eq box12112_10_gram538_checked box12112_10_gram541_checked

private def box12112_10_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram536_right.bind (run row12112Orientation.signs 32 0x615464835482845261324381846154618621652163214310421042966194408140316480431043b24031b26343b2b387b873b263b832b387b873b263b832b387b873b863b263b387b873b8639182b3879286b873b8638063b37286328673b263b37276324285728351828132))).map Grid.toRows)
private def box12112_10_gram544_run0 : Option (Grid 12) := box12112_10_gram544_run0Rows.map Grid.ofRows
private theorem box12112_10_gram544_run0_eq : (box12112_10_gram536_right.bind (run row12112Orientation.signs 32 0x615464835482845261324381846154618621652163214310421042966194408140316480431043b24031b26343b2b387b873b263b832b387b873b263b832b387b873b863b263b387b873b8639182b3879286b873b8638063b37286328673b263b37276324285728351828132)) = box12112_10_gram544_run0 := by decide +kernel

private def box12112_10_gram544_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram544_run0.bind (run row12112Orientation.signs 22 0x615464835482845261324381846154618621652163214310421042966194408140316480431043b24031b263))).map Grid.toRows)
private def box12112_10_gram544_run32 : Option (Grid 12) := box12112_10_gram544_run32Rows.map Grid.ofRows
private theorem box12112_10_gram544_run32_eq : (box12112_10_gram544_run0.bind (run row12112Orientation.signs 22 0x615464835482845261324381846154618621652163214310421042966194408140316480431043b24031b263)) = box12112_10_gram544_run32 := by decide +kernel

private theorem box12112_10_gram544_run : box12112_10_gram536_right.bind (run row12112Orientation.signs 54 0x615464835482845261324381846154618621652163214310421042966194408140316480431043b24031b26343b2b387b873b263b832b387b873b263b832b387b873b863b263b387b873b8639182b3879286b873b8638063b37286328673b263b37276324285728351828132) = box12112_10_gram544_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0x615464835482845261324381846154618621652163214310421042966194408140316480431043b24031b26343b2b387b873b263b832b387b873b263b832b387b873b863b263b387b873b8639182b3879286b873b8638063b37286328673b263b37276324285728351828132 box12112_10_gram544_run0_eq (box12112_10_gram544_run32_eq)

def box12112_10_gram544 : Tree 12 := .close 54 0x615464835482845261324381846154618621652163214310421042966194408140316480431043b24031b26343b2b387b873b263b832b387b873b263b832b387b873b863b263b387b873b8639182b3879286b873b8638063b37286328673b263b37276324285728351828132
private theorem box12112_10_gram544_checked : box12112_10_gram544.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram536_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram544_run (by decide +kernel)

def box12112_10_gram536 : Tree 12 := .split 5 0xb263b162613260326130 2 8 (-89047139133546) box12112_10_gram537 box12112_10_gram544
private theorem box12112_10_gram536_checked : box12112_10_gram536.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram535_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram536_run box12112_10_gram536_left_eq box12112_10_gram536_right_eq box12112_10_gram537_checked box12112_10_gram544_checked

private def box12112_10_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram535_right.bind (run row12112Orientation.signs 6 0xb1609163b063936265326130))).map Grid.toRows)
private def box12112_10_gram545_run0 : Option (Grid 12) := box12112_10_gram545_run0Rows.map Grid.ofRows
private theorem box12112_10_gram545_run0_eq : (box12112_10_gram535_right.bind (run row12112Orientation.signs 6 0xb1609163b063936265326130)) = box12112_10_gram545_run0 := by decide +kernel

private theorem box12112_10_gram545_run : box12112_10_gram535_right.bind (run row12112Orientation.signs 6 0xb1609163b063936265326130) = box12112_10_gram545_run0 :=
  box12112_10_gram545_run0_eq

private def box12112_10_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram545_run0 0 0 2 8 (-89047139133546) false).map Grid.toRows)
private def box12112_10_gram545_left : Option (Grid 12) := box12112_10_gram545_leftRows.map Grid.ofRows
private theorem box12112_10_gram545_left_eq : splitChild? row12112Orientation.signs box12112_10_gram545_run0 0 0 2 8 (-89047139133546) false = box12112_10_gram545_left := by decide +kernel

private def box12112_10_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram545_run0 0 0 2 8 (-89047139133546) true).map Grid.toRows)
private def box12112_10_gram545_right : Option (Grid 12) := box12112_10_gram545_rightRows.map Grid.ofRows
private theorem box12112_10_gram545_right_eq : splitChild? row12112Orientation.signs box12112_10_gram545_run0 0 0 2 8 (-89047139133546) true = box12112_10_gram545_right := by decide +kernel

private def box12112_10_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram545_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_10_gram546_run0 : Option (Grid 12) := box12112_10_gram546_run0Rows.map Grid.ofRows
private theorem box12112_10_gram546_run0_eq : (box12112_10_gram545_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_10_gram546_run0 := by decide +kernel

private theorem box12112_10_gram546_run : box12112_10_gram545_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_10_gram546_run0 :=
  box12112_10_gram546_run0_eq

private def box12112_10_gram546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram546_run0 0 0 3 6 (49537980528146) false).map Grid.toRows)
private def box12112_10_gram546_left : Option (Grid 12) := box12112_10_gram546_leftRows.map Grid.ofRows
private theorem box12112_10_gram546_left_eq : splitChild? row12112Orientation.signs box12112_10_gram546_run0 0 0 3 6 (49537980528146) false = box12112_10_gram546_left := by decide +kernel

private def box12112_10_gram546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram546_run0 0 0 3 6 (49537980528146) true).map Grid.toRows)
private def box12112_10_gram546_right : Option (Grid 12) := box12112_10_gram546_rightRows.map Grid.ofRows
private theorem box12112_10_gram546_right_eq : splitChild? row12112Orientation.signs box12112_10_gram546_run0 0 0 3 6 (49537980528146) true = box12112_10_gram546_right := by decide +kernel

private def box12112_10_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram546_left.bind (run row12112Orientation.signs 12 0xb37676838690806386909071706376839162906261326032))).map Grid.toRows)
private def box12112_10_gram547_run0 : Option (Grid 12) := box12112_10_gram547_run0Rows.map Grid.ofRows
private theorem box12112_10_gram547_run0_eq : (box12112_10_gram546_left.bind (run row12112Orientation.signs 12 0xb37676838690806386909071706376839162906261326032)) = box12112_10_gram547_run0 := by decide +kernel

private theorem box12112_10_gram547_run : box12112_10_gram546_left.bind (run row12112Orientation.signs 12 0xb37676838690806386909071706376839162906261326032) = box12112_10_gram547_run0 :=
  box12112_10_gram547_run0_eq

private def box12112_10_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram547_run0 0 0 2 8 (-100724403282856) false).map Grid.toRows)
private def box12112_10_gram547_left : Option (Grid 12) := box12112_10_gram547_leftRows.map Grid.ofRows
private theorem box12112_10_gram547_left_eq : splitChild? row12112Orientation.signs box12112_10_gram547_run0 0 0 2 8 (-100724403282856) false = box12112_10_gram547_left := by decide +kernel

private def box12112_10_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram547_run0 0 0 2 8 (-100724403282856) true).map Grid.toRows)
private def box12112_10_gram547_right : Option (Grid 12) := box12112_10_gram547_rightRows.map Grid.ofRows
private theorem box12112_10_gram547_right_eq : splitChild? row12112Orientation.signs box12112_10_gram547_run0 0 0 2 8 (-100724403282856) true = box12112_10_gram547_right := by decide +kernel

private def box12112_10_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram547_left.bind (run row12112Orientation.signs 32 0x42b3b2634263b372b3424321643042304210b26372634063b37240314321421042967683b2637263b3724031869064807683b26372638063b37243919071403186907683b26380637063b37293624391927190718690768372839183b26372638063936286328132))).map Grid.toRows)
private def box12112_10_gram548_run0 : Option (Grid 12) := box12112_10_gram548_run0Rows.map Grid.ofRows
private theorem box12112_10_gram548_run0_eq : (box12112_10_gram547_left.bind (run row12112Orientation.signs 32 0x42b3b2634263b372b3424321643042304210b26372634063b37240314321421042967683b2637263b3724031869064807683b26372638063b37243919071403186907683b26380637063b37293624391927190718690768372839183b26372638063936286328132)) = box12112_10_gram548_run0 := by decide +kernel

private def box12112_10_gram548_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram548_run0.bind (run row12112Orientation.signs 20 0x42b3b2634263b372b3424321643042304210b26372634063b37240314321421042967683b2637263))).map Grid.toRows)
private def box12112_10_gram548_run32 : Option (Grid 12) := box12112_10_gram548_run32Rows.map Grid.ofRows
private theorem box12112_10_gram548_run32_eq : (box12112_10_gram548_run0.bind (run row12112Orientation.signs 20 0x42b3b2634263b372b3424321643042304210b26372634063b37240314321421042967683b2637263)) = box12112_10_gram548_run32 := by decide +kernel

private theorem box12112_10_gram548_run : box12112_10_gram547_left.bind (run row12112Orientation.signs 52 0x42b3b2634263b372b3424321643042304210b26372634063b37240314321421042967683b2637263b3724031869064807683b26372638063b37243919071403186907683b26380637063b37293624391927190718690768372839183b26372638063936286328132) = box12112_10_gram548_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0x42b3b2634263b372b3424321643042304210b26372634063b37240314321421042967683b2637263b3724031869064807683b26372638063b37243919071403186907683b26380637063b37293624391927190718690768372839183b26372638063936286328132 box12112_10_gram548_run0_eq (box12112_10_gram548_run32_eq)

def box12112_10_gram548 : Tree 12 := .close 52 0x42b3b2634263b372b3424321643042304210b26372634063b37240314321421042967683b2637263b3724031869064807683b26372638063b37243919071403186907683b26380637063b37293624391927190718690768372839183b26372638063936286328132
private theorem box12112_10_gram548_checked : box12112_10_gram548.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram547_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram548_run (by decide +kernel)

private def box12112_10_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram547_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a1947183b563b26391825182b3726532813281307283b263538280327280))).map Grid.toRows)
private def box12112_10_gram549_run0 : Option (Grid 12) := box12112_10_gram549_run0Rows.map Grid.ofRows
private theorem box12112_10_gram549_run0_eq : (box12112_10_gram547_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a1947183b563b26391825182b3726532813281307283b263538280327280)) = box12112_10_gram549_run0 := by decide +kernel

private theorem box12112_10_gram549_run : box12112_10_gram547_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a1947183b563b26391825182b3726532813281307283b263538280327280) = box12112_10_gram549_run0 :=
  box12112_10_gram549_run0_eq

def box12112_10_gram549 : Tree 12 := .close 17 0x21b7b1a5a1947183b563b26391825182b3726532813281307283b263538280327280
private theorem box12112_10_gram549_checked : box12112_10_gram549.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram547_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram549_run (by decide +kernel)

def box12112_10_gram547 : Tree 12 := .split 12 0xb37676838690806386909071706376839162906261326032 2 8 (-100724403282856) box12112_10_gram548 box12112_10_gram549
private theorem box12112_10_gram547_checked : box12112_10_gram547.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram546_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram547_run box12112_10_gram547_left_eq box12112_10_gram547_right_eq box12112_10_gram548_checked box12112_10_gram549_checked

private def box12112_10_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram546_right.bind (run row12112Orientation.signs 7 0x7063a19476839162906261326032))).map Grid.toRows)
private def box12112_10_gram550_run0 : Option (Grid 12) := box12112_10_gram550_run0Rows.map Grid.ofRows
private theorem box12112_10_gram550_run0_eq : (box12112_10_gram546_right.bind (run row12112Orientation.signs 7 0x7063a19476839162906261326032)) = box12112_10_gram550_run0 := by decide +kernel

private theorem box12112_10_gram550_run : box12112_10_gram546_right.bind (run row12112Orientation.signs 7 0x7063a19476839162906261326032) = box12112_10_gram550_run0 :=
  box12112_10_gram550_run0_eq

private def box12112_10_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram550_run0 0 0 2 8 (-100724403282856) false).map Grid.toRows)
private def box12112_10_gram550_left : Option (Grid 12) := box12112_10_gram550_leftRows.map Grid.ofRows
private theorem box12112_10_gram550_left_eq : splitChild? row12112Orientation.signs box12112_10_gram550_run0 0 0 2 8 (-100724403282856) false = box12112_10_gram550_left := by decide +kernel

private def box12112_10_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram550_run0 0 0 2 8 (-100724403282856) true).map Grid.toRows)
private def box12112_10_gram550_right : Option (Grid 12) := box12112_10_gram550_rightRows.map Grid.ofRows
private theorem box12112_10_gram550_right_eq : splitChild? row12112Orientation.signs box12112_10_gram550_run0 0 0 2 8 (-100724403282856) true = box12112_10_gram550_right := by decide +kernel

private def box12112_10_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram550_left.bind (run row12112Orientation.signs 17 0x61946430432142966480403186908063439186909362927190717283918393628132))).map Grid.toRows)
private def box12112_10_gram551_run0 : Option (Grid 12) := box12112_10_gram551_run0Rows.map Grid.ofRows
private theorem box12112_10_gram551_run0_eq : (box12112_10_gram550_left.bind (run row12112Orientation.signs 17 0x61946430432142966480403186908063439186909362927190717283918393628132)) = box12112_10_gram551_run0 := by decide +kernel

private theorem box12112_10_gram551_run : box12112_10_gram550_left.bind (run row12112Orientation.signs 17 0x61946430432142966480403186908063439186909362927190717283918393628132) = box12112_10_gram551_run0 :=
  box12112_10_gram551_run0_eq

def box12112_10_gram551 : Tree 12 := .close 17 0x61946430432142966480403186908063439186909362927190717283918393628132
private theorem box12112_10_gram551_checked : box12112_10_gram551.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram550_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram551_run (by decide +kernel)

private def box12112_10_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram550_right.bind (run row12112Orientation.signs 14 0x21b7b1a57183b563b2635182b3726532813281307283b26380327280))).map Grid.toRows)
private def box12112_10_gram552_run0 : Option (Grid 12) := box12112_10_gram552_run0Rows.map Grid.ofRows
private theorem box12112_10_gram552_run0_eq : (box12112_10_gram550_right.bind (run row12112Orientation.signs 14 0x21b7b1a57183b563b2635182b3726532813281307283b26380327280)) = box12112_10_gram552_run0 := by decide +kernel

private theorem box12112_10_gram552_run : box12112_10_gram550_right.bind (run row12112Orientation.signs 14 0x21b7b1a57183b563b2635182b3726532813281307283b26380327280) = box12112_10_gram552_run0 :=
  box12112_10_gram552_run0_eq

def box12112_10_gram552 : Tree 12 := .close 14 0x21b7b1a57183b563b2635182b3726532813281307283b26380327280
private theorem box12112_10_gram552_checked : box12112_10_gram552.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram550_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram552_run (by decide +kernel)

def box12112_10_gram550 : Tree 12 := .split 7 0x7063a19476839162906261326032 2 8 (-100724403282856) box12112_10_gram551 box12112_10_gram552
private theorem box12112_10_gram550_checked : box12112_10_gram550.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram546_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram550_run box12112_10_gram550_left_eq box12112_10_gram550_right_eq box12112_10_gram551_checked box12112_10_gram552_checked

def box12112_10_gram546 : Tree 12 := .split 2 0x92717283 3 6 (49537980528146) box12112_10_gram547 box12112_10_gram550
private theorem box12112_10_gram546_checked : box12112_10_gram546.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram545_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram546_run box12112_10_gram546_left_eq box12112_10_gram546_right_eq box12112_10_gram547_checked box12112_10_gram550_checked

private def box12112_10_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram545_right.bind (run row12112Orientation.signs 32 0x845242b18461546164514251648051ba54969586b1a58465a194b563b263608291626532b132513254616480b38753869286b873b863b2638063658263826182b37286326532613260327283b2635382518286528132))).map Grid.toRows)
private def box12112_10_gram553_run0 : Option (Grid 12) := box12112_10_gram553_run0Rows.map Grid.ofRows
private theorem box12112_10_gram553_run0_eq : (box12112_10_gram545_right.bind (run row12112Orientation.signs 32 0x845242b18461546164514251648051ba54969586b1a58465a194b563b263608291626532b132513254616480b38753869286b873b863b2638063658263826182b37286326532613260327283b2635382518286528132)) = box12112_10_gram553_run0 := by decide +kernel

private def box12112_10_gram553_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram553_run0.bind (run row12112Orientation.signs 11 0x845242b18461546164514251648051ba54969586b1a5))).map Grid.toRows)
private def box12112_10_gram553_run32 : Option (Grid 12) := box12112_10_gram553_run32Rows.map Grid.ofRows
private theorem box12112_10_gram553_run32_eq : (box12112_10_gram553_run0.bind (run row12112Orientation.signs 11 0x845242b18461546164514251648051ba54969586b1a5)) = box12112_10_gram553_run32 := by decide +kernel

private theorem box12112_10_gram553_run : box12112_10_gram545_right.bind (run row12112Orientation.signs 43 0x845242b18461546164514251648051ba54969586b1a58465a194b563b263608291626532b132513254616480b38753869286b873b863b2638063658263826182b37286326532613260327283b2635382518286528132) = box12112_10_gram553_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x845242b18461546164514251648051ba54969586b1a58465a194b563b263608291626532b132513254616480b38753869286b873b863b2638063658263826182b37286326532613260327283b2635382518286528132 box12112_10_gram553_run0_eq (box12112_10_gram553_run32_eq)

def box12112_10_gram553 : Tree 12 := .close 43 0x845242b18461546164514251648051ba54969586b1a58465a194b563b263608291626532b132513254616480b38753869286b873b863b2638063658263826182b37286326532613260327283b2635382518286528132
private theorem box12112_10_gram553_checked : box12112_10_gram553.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram545_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram553_run (by decide +kernel)

def box12112_10_gram545 : Tree 12 := .split 6 0xb1609163b063936265326130 2 8 (-89047139133546) box12112_10_gram546 box12112_10_gram553
private theorem box12112_10_gram545_checked : box12112_10_gram545.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram535_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram545_run box12112_10_gram545_left_eq box12112_10_gram545_right_eq box12112_10_gram546_checked box12112_10_gram553_checked

def box12112_10_gram535 : Tree 12 := .split 2 0x92717283 3 6 (37516303597493) box12112_10_gram536 box12112_10_gram545
private theorem box12112_10_gram535_checked : box12112_10_gram535.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram534_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram535_run box12112_10_gram535_left_eq box12112_10_gram535_right_eq box12112_10_gram536_checked box12112_10_gram545_checked

private def box12112_10_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram534_right.bind (run row12112Orientation.signs 20 0x71547483718381635482618251828632813243817521842142857283826381636382618286528132))).map Grid.toRows)
private def box12112_10_gram554_run0 : Option (Grid 12) := box12112_10_gram554_run0Rows.map Grid.ofRows
private theorem box12112_10_gram554_run0_eq : (box12112_10_gram534_right.bind (run row12112Orientation.signs 20 0x71547483718381635482618251828632813243817521842142857283826381636382618286528132)) = box12112_10_gram554_run0 := by decide +kernel

private theorem box12112_10_gram554_run : box12112_10_gram534_right.bind (run row12112Orientation.signs 20 0x71547483718381635482618251828632813243817521842142857283826381636382618286528132) = box12112_10_gram554_run0 :=
  box12112_10_gram554_run0_eq

def box12112_10_gram554 : Tree 12 := .close 20 0x71547483718381635482618251828632813243817521842142857283826381636382618286528132
private theorem box12112_10_gram554_checked : box12112_10_gram554.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram534_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram554_run (by decide +kernel)

def box12112_10_gram534 : Tree 12 := .split 6 0x513251205063865265326032 2 8 (-65692610834926) box12112_10_gram535 box12112_10_gram554
private theorem box12112_10_gram534_checked : box12112_10_gram534.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram533_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram534_run box12112_10_gram534_left_eq box12112_10_gram534_right_eq box12112_10_gram535_checked box12112_10_gram554_checked

private def box12112_10_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram533_right.bind (run row12112Orientation.signs 7 0x9021867392717263706361326032))).map Grid.toRows)
private def box12112_10_gram555_run0 : Option (Grid 12) := box12112_10_gram555_run0Rows.map Grid.ofRows
private theorem box12112_10_gram555_run0_eq : (box12112_10_gram533_right.bind (run row12112Orientation.signs 7 0x9021867392717263706361326032)) = box12112_10_gram555_run0 := by decide +kernel

private theorem box12112_10_gram555_run : box12112_10_gram533_right.bind (run row12112Orientation.signs 7 0x9021867392717263706361326032) = box12112_10_gram555_run0 :=
  box12112_10_gram555_run0_eq

private def box12112_10_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram555_run0 0 0 2 8 (-65692610834926) false).map Grid.toRows)
private def box12112_10_gram555_left : Option (Grid 12) := box12112_10_gram555_leftRows.map Grid.ofRows
private theorem box12112_10_gram555_left_eq : splitChild? row12112Orientation.signs box12112_10_gram555_run0 0 0 2 8 (-65692610834926) false = box12112_10_gram555_left := by decide +kernel

private def box12112_10_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram555_run0 0 0 2 8 (-65692610834926) true).map Grid.toRows)
private def box12112_10_gram555_right : Option (Grid 12) := box12112_10_gram555_rightRows.map Grid.ofRows
private theorem box12112_10_gram555_right_eq : splitChild? row12112Orientation.signs box12112_10_gram555_run0 0 0 2 8 (-65692610834926) true = box12112_10_gram555_right := by decide +kernel

private def box12112_10_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram555_left.bind (run row12112Orientation.signs 10 0x4210403143919162927191709362906292717283))).map Grid.toRows)
private def box12112_10_gram556_run0 : Option (Grid 12) := box12112_10_gram556_run0Rows.map Grid.ofRows
private theorem box12112_10_gram556_run0_eq : (box12112_10_gram555_left.bind (run row12112Orientation.signs 10 0x4210403143919162927191709362906292717283)) = box12112_10_gram556_run0 := by decide +kernel

private theorem box12112_10_gram556_run : box12112_10_gram555_left.bind (run row12112Orientation.signs 10 0x4210403143919162927191709362906292717283) = box12112_10_gram556_run0 :=
  box12112_10_gram556_run0_eq

private def box12112_10_gram556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram556_run0 0 0 3 6 (85603011320107) false).map Grid.toRows)
private def box12112_10_gram556_left : Option (Grid 12) := box12112_10_gram556_leftRows.map Grid.ofRows
private theorem box12112_10_gram556_left_eq : splitChild? row12112Orientation.signs box12112_10_gram556_run0 0 0 3 6 (85603011320107) false = box12112_10_gram556_left := by decide +kernel

private def box12112_10_gram556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram556_run0 0 0 3 6 (85603011320107) true).map Grid.toRows)
private def box12112_10_gram556_right : Option (Grid 12) := box12112_10_gram556_rightRows.map Grid.ofRows
private theorem box12112_10_gram556_right_eq : splitChild? row12112Orientation.signs box12112_10_gram556_run0 0 0 3 6 (85603011320107) true = box12112_10_gram556_right := by decide +kernel

private def box12112_10_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram556_left.bind (run row12112Orientation.signs 25 0x6194643242616421432142304296619440314321643042304210403143214210439140319362439192717263916261326032))).map Grid.toRows)
private def box12112_10_gram557_run0 : Option (Grid 12) := box12112_10_gram557_run0Rows.map Grid.ofRows
private theorem box12112_10_gram557_run0_eq : (box12112_10_gram556_left.bind (run row12112Orientation.signs 25 0x6194643242616421432142304296619440314321643042304210403143214210439140319362439192717263916261326032)) = box12112_10_gram557_run0 := by decide +kernel

private theorem box12112_10_gram557_run : box12112_10_gram556_left.bind (run row12112Orientation.signs 25 0x6194643242616421432142304296619440314321643042304210403143214210439140319362439192717263916261326032) = box12112_10_gram557_run0 :=
  box12112_10_gram557_run0_eq

def box12112_10_gram557 : Tree 12 := .close 25 0x6194643242616421432142304296619440314321643042304210403143214210439140319362439192717263916261326032
private theorem box12112_10_gram557_checked : box12112_10_gram557.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram556_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram557_run (by decide +kernel)

private def box12112_10_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram556_right.bind (run row12112Orientation.signs 32 0xb241b4214230b2634263b372b172b342b2614031432142304296b1a46194b43264324031432142304296b172403143216430423042104031432172634391b120a1947683b263b0639362916261326032))).map Grid.toRows)
private def box12112_10_gram558_run0 : Option (Grid 12) := box12112_10_gram558_run0Rows.map Grid.ofRows
private theorem box12112_10_gram558_run0_eq : (box12112_10_gram556_right.bind (run row12112Orientation.signs 32 0xb241b4214230b2634263b372b172b342b2614031432142304296b1a46194b43264324031432142304296b172403143216430423042104031432172634391b120a1947683b263b0639362916261326032)) = box12112_10_gram558_run0 := by decide +kernel

private def box12112_10_gram558_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram558_run0.bind (run row12112Orientation.signs 8 0xb241b4214230b2634263b372b172b342))).map Grid.toRows)
private def box12112_10_gram558_run32 : Option (Grid 12) := box12112_10_gram558_run32Rows.map Grid.ofRows
private theorem box12112_10_gram558_run32_eq : (box12112_10_gram558_run0.bind (run row12112Orientation.signs 8 0xb241b4214230b2634263b372b172b342)) = box12112_10_gram558_run32 := by decide +kernel

private theorem box12112_10_gram558_run : box12112_10_gram556_right.bind (run row12112Orientation.signs 40 0xb241b4214230b2634263b372b172b342b2614031432142304296b1a46194b43264324031432142304296b172403143216430423042104031432172634391b120a1947683b263b0639362916261326032) = box12112_10_gram558_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb241b4214230b2634263b372b172b342b2614031432142304296b1a46194b43264324031432142304296b172403143216430423042104031432172634391b120a1947683b263b0639362916261326032 box12112_10_gram558_run0_eq (box12112_10_gram558_run32_eq)

def box12112_10_gram558 : Tree 12 := .close 40 0xb241b4214230b2634263b372b172b342b2614031432142304296b1a46194b43264324031432142304296b172403143216430423042104031432172634391b120a1947683b263b0639362916261326032
private theorem box12112_10_gram558_checked : box12112_10_gram558.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram556_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram558_run (by decide +kernel)

def box12112_10_gram556 : Tree 12 := .split 10 0x4210403143919162927191709362906292717283 3 6 (85603011320107) box12112_10_gram557 box12112_10_gram558
private theorem box12112_10_gram556_checked : box12112_10_gram556.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram555_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram556_run box12112_10_gram556_left_eq box12112_10_gram556_right_eq box12112_10_gram557_checked box12112_10_gram558_checked

private def box12112_10_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram555_right.bind (run row12112Orientation.signs 3 0x816286328132))).map Grid.toRows)
private def box12112_10_gram559_run0 : Option (Grid 12) := box12112_10_gram559_run0Rows.map Grid.ofRows
private theorem box12112_10_gram559_run0_eq : (box12112_10_gram555_right.bind (run row12112Orientation.signs 3 0x816286328132)) = box12112_10_gram559_run0 := by decide +kernel

private theorem box12112_10_gram559_run : box12112_10_gram555_right.bind (run row12112Orientation.signs 3 0x816286328132) = box12112_10_gram559_run0 :=
  box12112_10_gram559_run0_eq

def box12112_10_gram559 : Tree 12 := .close 3 0x816286328132
private theorem box12112_10_gram559_checked : box12112_10_gram559.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram555_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram559_run (by decide +kernel)

def box12112_10_gram555 : Tree 12 := .split 7 0x9021867392717263706361326032 2 8 (-65692610834926) box12112_10_gram556 box12112_10_gram559
private theorem box12112_10_gram555_checked : box12112_10_gram555.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram533_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram555_run box12112_10_gram555_left_eq box12112_10_gram555_right_eq box12112_10_gram556_checked box12112_10_gram559_checked

def box12112_10_gram533 : Tree 12 := .split 17 0x21304210321021303210213032102130321021303210213061203210425372302130 3 6 (61559657458800) box12112_10_gram534 box12112_10_gram555
theorem box12112_10_gram533_checked : box12112_10_gram533.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram489_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram533_run box12112_10_gram533_left_eq box12112_10_gram533_right_eq box12112_10_gram534_checked box12112_10_gram555_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
