module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

/-! # Gram checks for row 12112 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_18_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram731_left.bind (run row12112Orientation.signs 5 0x51325120506265326032))).map Grid.toRows)
private def box12112_18_gram732_run0 : Option (Grid 12) := box12112_18_gram732_run0Rows.map Grid.ofRows
private theorem box12112_18_gram732_run0_eq : (box12112_18_gram731_left.bind (run row12112Orientation.signs 5 0x51325120506265326032)) = box12112_18_gram732_run0 := by decide +kernel

private theorem box12112_18_gram732_run : box12112_18_gram731_left.bind (run row12112Orientation.signs 5 0x51325120506265326032) = box12112_18_gram732_run0 :=
  box12112_18_gram732_run0_eq

private def box12112_18_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram732_run0 0 0 2 8 (-69312436210029) false).map Grid.toRows)
private def box12112_18_gram732_left : Option (Grid 12) := box12112_18_gram732_leftRows.map Grid.ofRows
private theorem box12112_18_gram732_left_eq : splitChild? row12112Orientation.signs box12112_18_gram732_run0 0 0 2 8 (-69312436210029) false = box12112_18_gram732_left := by decide +kernel

private def box12112_18_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram732_run0 0 0 2 8 (-69312436210029) true).map Grid.toRows)
private def box12112_18_gram732_right : Option (Grid 12) := box12112_18_gram732_rightRows.map Grid.ofRows
private theorem box12112_18_gram732_right_eq : splitChild? row12112Orientation.signs box12112_18_gram732_run0 0 0 2 8 (-69312436210029) true = box12112_18_gram732_right := by decide +kernel

private def box12112_18_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram732_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_18_gram733_run0 : Option (Grid 12) := box12112_18_gram733_run0Rows.map Grid.ofRows
private theorem box12112_18_gram733_run0_eq : (box12112_18_gram732_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_18_gram733_run0 := by decide +kernel

private theorem box12112_18_gram733_run : box12112_18_gram732_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_18_gram733_run0 :=
  box12112_18_gram733_run0_eq

private def box12112_18_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram733_run0 0 0 3 6 (40573503311110) false).map Grid.toRows)
private def box12112_18_gram733_left : Option (Grid 12) := box12112_18_gram733_leftRows.map Grid.ofRows
private theorem box12112_18_gram733_left_eq : splitChild? row12112Orientation.signs box12112_18_gram733_run0 0 0 3 6 (40573503311110) false = box12112_18_gram733_left := by decide +kernel

private def box12112_18_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram733_run0 0 0 3 6 (40573503311110) true).map Grid.toRows)
private def box12112_18_gram733_right : Option (Grid 12) := box12112_18_gram733_rightRows.map Grid.ofRows
private theorem box12112_18_gram733_right_eq : splitChild? row12112Orientation.signs box12112_18_gram733_run0 0 0 3 6 (40573503311110) true = box12112_18_gram733_right := by decide +kernel

private def box12112_18_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram733_left.bind (run row12112Orientation.signs 2 0xb1626132))).map Grid.toRows)
private def box12112_18_gram734_run0 : Option (Grid 12) := box12112_18_gram734_run0Rows.map Grid.ofRows
private theorem box12112_18_gram734_run0_eq : (box12112_18_gram733_left.bind (run row12112Orientation.signs 2 0xb1626132)) = box12112_18_gram734_run0 := by decide +kernel

private theorem box12112_18_gram734_run : box12112_18_gram733_left.bind (run row12112Orientation.signs 2 0xb1626132) = box12112_18_gram734_run0 :=
  box12112_18_gram734_run0_eq

private def box12112_18_gram734_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram734_run0 0 0 2 8 (-92309950884087) false).map Grid.toRows)
private def box12112_18_gram734_left : Option (Grid 12) := box12112_18_gram734_leftRows.map Grid.ofRows
private theorem box12112_18_gram734_left_eq : splitChild? row12112Orientation.signs box12112_18_gram734_run0 0 0 2 8 (-92309950884087) false = box12112_18_gram734_left := by decide +kernel

private def box12112_18_gram734_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram734_run0 0 0 2 8 (-92309950884087) true).map Grid.toRows)
private def box12112_18_gram734_right : Option (Grid 12) := box12112_18_gram734_rightRows.map Grid.ofRows
private theorem box12112_18_gram734_right_eq : splitChild? row12112Orientation.signs box12112_18_gram734_run0 0 0 2 8 (-92309950884087) true = box12112_18_gram734_right := by decide +kernel

private def box12112_18_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram734_left.bind (run row12112Orientation.signs 3 0x728386328132))).map Grid.toRows)
private def box12112_18_gram735_run0 : Option (Grid 12) := box12112_18_gram735_run0Rows.map Grid.ofRows
private theorem box12112_18_gram735_run0_eq : (box12112_18_gram734_left.bind (run row12112Orientation.signs 3 0x728386328132)) = box12112_18_gram735_run0 := by decide +kernel

private theorem box12112_18_gram735_run : box12112_18_gram734_left.bind (run row12112Orientation.signs 3 0x728386328132) = box12112_18_gram735_run0 :=
  box12112_18_gram735_run0_eq

private def box12112_18_gram735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram735_run0 0 0 3 6 (28664644672305) false).map Grid.toRows)
private def box12112_18_gram735_left : Option (Grid 12) := box12112_18_gram735_leftRows.map Grid.ofRows
private theorem box12112_18_gram735_left_eq : splitChild? row12112Orientation.signs box12112_18_gram735_run0 0 0 3 6 (28664644672305) false = box12112_18_gram735_left := by decide +kernel

private def box12112_18_gram735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram735_run0 0 0 3 6 (28664644672305) true).map Grid.toRows)
private def box12112_18_gram735_right : Option (Grid 12) := box12112_18_gram735_rightRows.map Grid.ofRows
private theorem box12112_18_gram735_right_eq : splitChild? row12112Orientation.signs box12112_18_gram735_run0 0 0 3 6 (28664644672305) true = box12112_18_gram735_right := by decide +kernel

private def box12112_18_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram735_left.bind (run row12112Orientation.signs 12 0x869070639071768391838673706393629062863276326032))).map Grid.toRows)
private def box12112_18_gram736_run0 : Option (Grid 12) := box12112_18_gram736_run0Rows.map Grid.ofRows
private theorem box12112_18_gram736_run0_eq : (box12112_18_gram735_left.bind (run row12112Orientation.signs 12 0x869070639071768391838673706393629062863276326032)) = box12112_18_gram736_run0 := by decide +kernel

private theorem box12112_18_gram736_run : box12112_18_gram735_left.bind (run row12112Orientation.signs 12 0x869070639071768391838673706393629062863276326032) = box12112_18_gram736_run0 :=
  box12112_18_gram736_run0_eq

private def box12112_18_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram736_run0 0 0 2 8 (-103808708221116) false).map Grid.toRows)
private def box12112_18_gram736_left : Option (Grid 12) := box12112_18_gram736_leftRows.map Grid.ofRows
private theorem box12112_18_gram736_left_eq : splitChild? row12112Orientation.signs box12112_18_gram736_run0 0 0 2 8 (-103808708221116) false = box12112_18_gram736_left := by decide +kernel

private def box12112_18_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram736_run0 0 0 2 8 (-103808708221116) true).map Grid.toRows)
private def box12112_18_gram736_right : Option (Grid 12) := box12112_18_gram736_rightRows.map Grid.ofRows
private theorem box12112_18_gram736_right_eq : splitChild? row12112Orientation.signs box12112_18_gram736_run0 0 0 2 8 (-103808708221116) true = box12112_18_gram736_right := by decide +kernel

private def box12112_18_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram736_left.bind (run row12112Orientation.signs 10 0x8196819391838692936292719286728386328132))).map Grid.toRows)
private def box12112_18_gram737_run0 : Option (Grid 12) := box12112_18_gram737_run0Rows.map Grid.ofRows
private theorem box12112_18_gram737_run0_eq : (box12112_18_gram736_left.bind (run row12112Orientation.signs 10 0x8196819391838692936292719286728386328132)) = box12112_18_gram737_run0 := by decide +kernel

private theorem box12112_18_gram737_run : box12112_18_gram736_left.bind (run row12112Orientation.signs 10 0x8196819391838692936292719286728386328132) = box12112_18_gram737_run0 :=
  box12112_18_gram737_run0_eq

def box12112_18_gram737 : Tree 12 := .close 10 0x8196819391838692936292719286728386328132
private theorem box12112_18_gram737_checked : box12112_18_gram737.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram736_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram737_run (by decide +kernel)

private def box12112_18_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram736_right.bind (run row12112Orientation.signs 3 0x768386909071))).map Grid.toRows)
private def box12112_18_gram738_run0 : Option (Grid 12) := box12112_18_gram738_run0Rows.map Grid.ofRows
private theorem box12112_18_gram738_run0_eq : (box12112_18_gram736_right.bind (run row12112Orientation.signs 3 0x768386909071)) = box12112_18_gram738_run0 := by decide +kernel

private theorem box12112_18_gram738_run : box12112_18_gram736_right.bind (run row12112Orientation.signs 3 0x768386909071) = box12112_18_gram738_run0 :=
  box12112_18_gram738_run0_eq

private def box12112_18_gram738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram738_run0 0 0 2 3 (94670445582680) false).map Grid.toRows)
private def box12112_18_gram738_left : Option (Grid 12) := box12112_18_gram738_leftRows.map Grid.ofRows
private theorem box12112_18_gram738_left_eq : splitChild? row12112Orientation.signs box12112_18_gram738_run0 0 0 2 3 (94670445582680) false = box12112_18_gram738_left := by decide +kernel

private def box12112_18_gram738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram738_run0 0 0 2 3 (94670445582680) true).map Grid.toRows)
private def box12112_18_gram738_right : Option (Grid 12) := box12112_18_gram738_rightRows.map Grid.ofRows
private theorem box12112_18_gram738_right_eq : splitChild? row12112Orientation.signs box12112_18_gram738_run0 0 0 2 3 (94670445582680) true = box12112_18_gram738_right := by decide +kernel

private def box12112_18_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram738_left.bind (run row12112Orientation.signs 32 0xb762763272b1b271b1a5a1947183b563b263a9825182b372b1726532813251329271a2515120b276a1947683728391837183726381635382508293628632613280322130))).map Grid.toRows)
private def box12112_18_gram739_run0 : Option (Grid 12) := box12112_18_gram739_run0Rows.map Grid.ofRows
private theorem box12112_18_gram739_run0_eq : (box12112_18_gram738_left.bind (run row12112Orientation.signs 32 0xb762763272b1b271b1a5a1947183b563b263a9825182b372b1726532813251329271a2515120b276a1947683728391837183726381635382508293628632613280322130)) = box12112_18_gram739_run0 := by decide +kernel

private def box12112_18_gram739_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram739_run0.bind (run row12112Orientation.signs 2 0xb7627632))).map Grid.toRows)
private def box12112_18_gram739_run32 : Option (Grid 12) := box12112_18_gram739_run32Rows.map Grid.ofRows
private theorem box12112_18_gram739_run32_eq : (box12112_18_gram739_run0.bind (run row12112Orientation.signs 2 0xb7627632)) = box12112_18_gram739_run32 := by decide +kernel

private theorem box12112_18_gram739_run : box12112_18_gram738_left.bind (run row12112Orientation.signs 34 0xb762763272b1b271b1a5a1947183b563b263a9825182b372b1726532813251329271a2515120b276a1947683728391837183726381635382508293628632613280322130) = box12112_18_gram739_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb762763272b1b271b1a5a1947183b563b263a9825182b372b1726532813251329271a2515120b276a1947683728391837183726381635382508293628632613280322130 box12112_18_gram739_run0_eq (box12112_18_gram739_run32_eq)

def box12112_18_gram739 : Tree 12 := .close 34 0xb762763272b1b271b1a5a1947183b563b263a9825182b372b1726532813251329271a2515120b276a1947683728391837183726381635382508293628632613280322130
private theorem box12112_18_gram739_checked : box12112_18_gram739.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram738_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram739_run (by decide +kernel)

private def box12112_18_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram738_right.bind (run row12112Orientation.signs 32 0x8064846340638491649164814031432186906480813080968493918381638063938293629062603243919271907142518690213042103210928672839183706393829362906286327632813261325132603292712130))).map Grid.toRows)
private def box12112_18_gram740_run0 : Option (Grid 12) := box12112_18_gram740_run0Rows.map Grid.ofRows
private theorem box12112_18_gram740_run0_eq : (box12112_18_gram738_right.bind (run row12112Orientation.signs 32 0x8064846340638491649164814031432186906480813080968493918381638063938293629062603243919271907142518690213042103210928672839183706393829362906286327632813261325132603292712130)) = box12112_18_gram740_run0 := by decide +kernel

private def box12112_18_gram740_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram740_run0.bind (run row12112Orientation.signs 11 0x80648463406384916491648140314321869064808130))).map Grid.toRows)
private def box12112_18_gram740_run32 : Option (Grid 12) := box12112_18_gram740_run32Rows.map Grid.ofRows
private theorem box12112_18_gram740_run32_eq : (box12112_18_gram740_run0.bind (run row12112Orientation.signs 11 0x80648463406384916491648140314321869064808130)) = box12112_18_gram740_run32 := by decide +kernel

private theorem box12112_18_gram740_run : box12112_18_gram738_right.bind (run row12112Orientation.signs 43 0x8064846340638491649164814031432186906480813080968493918381638063938293629062603243919271907142518690213042103210928672839183706393829362906286327632813261325132603292712130) = box12112_18_gram740_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x8064846340638491649164814031432186906480813080968493918381638063938293629062603243919271907142518690213042103210928672839183706393829362906286327632813261325132603292712130 box12112_18_gram740_run0_eq (box12112_18_gram740_run32_eq)

def box12112_18_gram740 : Tree 12 := .close 43 0x8064846340638491649164814031432186906480813080968493918381638063938293629062603243919271907142518690213042103210928672839183706393829362906286327632813261325132603292712130
private theorem box12112_18_gram740_checked : box12112_18_gram740.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram738_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram740_run (by decide +kernel)

def box12112_18_gram738 : Tree 12 := .split 3 0x768386909071 2 3 (94670445582680) box12112_18_gram739 box12112_18_gram740
private theorem box12112_18_gram738_checked : box12112_18_gram738.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram736_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram738_run box12112_18_gram738_left_eq box12112_18_gram738_right_eq box12112_18_gram739_checked box12112_18_gram740_checked

def box12112_18_gram736 : Tree 12 := .split 12 0x869070639071768391838673706393629062863276326032 2 8 (-103808708221116) box12112_18_gram737 box12112_18_gram738
private theorem box12112_18_gram736_checked : box12112_18_gram736.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram735_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram736_run box12112_18_gram736_left_eq box12112_18_gram736_right_eq box12112_18_gram737_checked box12112_18_gram738_checked

private def box12112_18_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram735_right.bind (run row12112Orientation.signs 11 0x86909071706393629271768391839362906286526032))).map Grid.toRows)
private def box12112_18_gram741_run0 : Option (Grid 12) := box12112_18_gram741_run0Rows.map Grid.ofRows
private theorem box12112_18_gram741_run0_eq : (box12112_18_gram735_right.bind (run row12112Orientation.signs 11 0x86909071706393629271768391839362906286526032)) = box12112_18_gram741_run0 := by decide +kernel

private theorem box12112_18_gram741_run : box12112_18_gram735_right.bind (run row12112Orientation.signs 11 0x86909071706393629271768391839362906286526032) = box12112_18_gram741_run0 :=
  box12112_18_gram741_run0_eq

private def box12112_18_gram741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram741_run0 0 0 2 8 (-103808708221116) false).map Grid.toRows)
private def box12112_18_gram741_left : Option (Grid 12) := box12112_18_gram741_leftRows.map Grid.ofRows
private theorem box12112_18_gram741_left_eq : splitChild? row12112Orientation.signs box12112_18_gram741_run0 0 0 2 8 (-103808708221116) false = box12112_18_gram741_left := by decide +kernel

private def box12112_18_gram741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram741_run0 0 0 2 8 (-103808708221116) true).map Grid.toRows)
private def box12112_18_gram741_right : Option (Grid 12) := box12112_18_gram741_rightRows.map Grid.ofRows
private theorem box12112_18_gram741_right_eq : splitChild? row12112Orientation.signs box12112_18_gram741_run0 0 0 2 8 (-103808708221116) true = box12112_18_gram741_right := by decide +kernel

private def box12112_18_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram741_left.bind (run row12112Orientation.signs 32 0x916464838463842143218690849064304230429692868193648380634063849143919071903140314321869091837063938293629062439192719071928676837283918386328132))).map Grid.toRows)
private def box12112_18_gram742_run0 : Option (Grid 12) := box12112_18_gram742_run0Rows.map Grid.ofRows
private theorem box12112_18_gram742_run0_eq : (box12112_18_gram741_left.bind (run row12112Orientation.signs 32 0x916464838463842143218690849064304230429692868193648380634063849143919071903140314321869091837063938293629062439192719071928676837283918386328132)) = box12112_18_gram742_run0 := by decide +kernel

private def box12112_18_gram742_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram742_run0.bind (run row12112Orientation.signs 4 0x9164648384638421))).map Grid.toRows)
private def box12112_18_gram742_run32 : Option (Grid 12) := box12112_18_gram742_run32Rows.map Grid.ofRows
private theorem box12112_18_gram742_run32_eq : (box12112_18_gram742_run0.bind (run row12112Orientation.signs 4 0x9164648384638421)) = box12112_18_gram742_run32 := by decide +kernel

private theorem box12112_18_gram742_run : box12112_18_gram741_left.bind (run row12112Orientation.signs 36 0x916464838463842143218690849064304230429692868193648380634063849143919071903140314321869091837063938293629062439192719071928676837283918386328132) = box12112_18_gram742_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x916464838463842143218690849064304230429692868193648380634063849143919071903140314321869091837063938293629062439192719071928676837283918386328132 box12112_18_gram742_run0_eq (box12112_18_gram742_run32_eq)

def box12112_18_gram742 : Tree 12 := .close 36 0x916464838463842143218690849064304230429692868193648380634063849143919071903140314321869091837063938293629062439192719071928676837283918386328132
private theorem box12112_18_gram742_checked : box12112_18_gram742.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram741_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram742_run (by decide +kernel)

private def box12112_18_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram741_right.bind (run row12112Orientation.signs 1 0x7683))).map Grid.toRows)
private def box12112_18_gram743_run0 : Option (Grid 12) := box12112_18_gram743_run0Rows.map Grid.ofRows
private theorem box12112_18_gram743_run0_eq : (box12112_18_gram741_right.bind (run row12112Orientation.signs 1 0x7683)) = box12112_18_gram743_run0 := by decide +kernel

private theorem box12112_18_gram743_run : box12112_18_gram741_right.bind (run row12112Orientation.signs 1 0x7683) = box12112_18_gram743_run0 :=
  box12112_18_gram743_run0_eq

private def box12112_18_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram743_run0 0 0 2 3 (94670445582680) false).map Grid.toRows)
private def box12112_18_gram743_left : Option (Grid 12) := box12112_18_gram743_leftRows.map Grid.ofRows
private theorem box12112_18_gram743_left_eq : splitChild? row12112Orientation.signs box12112_18_gram743_run0 0 0 2 3 (94670445582680) false = box12112_18_gram743_left := by decide +kernel

private def box12112_18_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram743_run0 0 0 2 3 (94670445582680) true).map Grid.toRows)
private def box12112_18_gram743_right : Option (Grid 12) := box12112_18_gram743_rightRows.map Grid.ofRows
private theorem box12112_18_gram743_right_eq : splitChild? row12112Orientation.signs box12112_18_gram743_run0 0 0 2 3 (94670445582680) true = box12112_18_gram743_right := by decide +kernel

private def box12112_18_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram743_left.bind (run row12112Orientation.signs 20 0x21b7b1a5a1947183b563b2635182b37265328132b276768372839183726381635382936286326132))).map Grid.toRows)
private def box12112_18_gram744_run0 : Option (Grid 12) := box12112_18_gram744_run0Rows.map Grid.ofRows
private theorem box12112_18_gram744_run0_eq : (box12112_18_gram743_left.bind (run row12112Orientation.signs 20 0x21b7b1a5a1947183b563b2635182b37265328132b276768372839183726381635382936286326132)) = box12112_18_gram744_run0 := by decide +kernel

private theorem box12112_18_gram744_run : box12112_18_gram743_left.bind (run row12112Orientation.signs 20 0x21b7b1a5a1947183b563b2635182b37265328132b276768372839183726381635382936286326132) = box12112_18_gram744_run0 :=
  box12112_18_gram744_run0_eq

def box12112_18_gram744 : Tree 12 := .close 20 0x21b7b1a5a1947183b563b2635182b37265328132b276768372839183726381635382936286326132
private theorem box12112_18_gram744_checked : box12112_18_gram744.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram743_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram744_run (by decide +kernel)

private def box12112_18_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram743_right.bind (run row12112Orientation.signs 26 0x96416430619491838163406393626432813261326032403143218690439190714251213042103210918390628132513260322130))).map Grid.toRows)
private def box12112_18_gram745_run0 : Option (Grid 12) := box12112_18_gram745_run0Rows.map Grid.ofRows
private theorem box12112_18_gram745_run0_eq : (box12112_18_gram743_right.bind (run row12112Orientation.signs 26 0x96416430619491838163406393626432813261326032403143218690439190714251213042103210918390628132513260322130)) = box12112_18_gram745_run0 := by decide +kernel

private theorem box12112_18_gram745_run : box12112_18_gram743_right.bind (run row12112Orientation.signs 26 0x96416430619491838163406393626432813261326032403143218690439190714251213042103210918390628132513260322130) = box12112_18_gram745_run0 :=
  box12112_18_gram745_run0_eq

def box12112_18_gram745 : Tree 12 := .close 26 0x96416430619491838163406393626432813261326032403143218690439190714251213042103210918390628132513260322130
private theorem box12112_18_gram745_checked : box12112_18_gram745.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram743_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram745_run (by decide +kernel)

def box12112_18_gram743 : Tree 12 := .split 1 0x7683 2 3 (94670445582680) box12112_18_gram744 box12112_18_gram745
private theorem box12112_18_gram743_checked : box12112_18_gram743.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram741_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram743_run box12112_18_gram743_left_eq box12112_18_gram743_right_eq box12112_18_gram744_checked box12112_18_gram745_checked

def box12112_18_gram741 : Tree 12 := .split 11 0x86909071706393629271768391839362906286526032 2 8 (-103808708221116) box12112_18_gram742 box12112_18_gram743
private theorem box12112_18_gram741_checked : box12112_18_gram741.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram735_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram741_run box12112_18_gram741_left_eq box12112_18_gram741_right_eq box12112_18_gram742_checked box12112_18_gram743_checked

def box12112_18_gram735 : Tree 12 := .split 3 0x728386328132 3 6 (28664644672305) box12112_18_gram736 box12112_18_gram741
private theorem box12112_18_gram735_checked : box12112_18_gram735.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram734_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram735_run box12112_18_gram735_left_eq box12112_18_gram735_right_eq box12112_18_gram736_checked box12112_18_gram741_checked

private def box12112_18_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram734_right.bind (run row12112Orientation.signs 4 0x7283728186528132))).map Grid.toRows)
private def box12112_18_gram746_run0 : Option (Grid 12) := box12112_18_gram746_run0Rows.map Grid.ofRows
private theorem box12112_18_gram746_run0_eq : (box12112_18_gram734_right.bind (run row12112Orientation.signs 4 0x7283728186528132)) = box12112_18_gram746_run0 := by decide +kernel

private theorem box12112_18_gram746_run : box12112_18_gram734_right.bind (run row12112Orientation.signs 4 0x7283728186528132) = box12112_18_gram746_run0 :=
  box12112_18_gram746_run0_eq

private def box12112_18_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram746_run0 0 0 3 6 (28664644672305) false).map Grid.toRows)
private def box12112_18_gram746_left : Option (Grid 12) := box12112_18_gram746_leftRows.map Grid.ofRows
private theorem box12112_18_gram746_left_eq : splitChild? row12112Orientation.signs box12112_18_gram746_run0 0 0 3 6 (28664644672305) false = box12112_18_gram746_left := by decide +kernel

private def box12112_18_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram746_run0 0 0 3 6 (28664644672305) true).map Grid.toRows)
private def box12112_18_gram746_right : Option (Grid 12) := box12112_18_gram746_rightRows.map Grid.ofRows
private theorem box12112_18_gram746_right_eq : splitChild? row12112Orientation.signs box12112_18_gram746_run0 0 0 3 6 (28664644672305) true = box12112_18_gram746_right := by decide +kernel

private def box12112_18_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram746_left.bind (run row12112Orientation.signs 5 0xb873b372b263b372b263))).map Grid.toRows)
private def box12112_18_gram747_run0 : Option (Grid 12) := box12112_18_gram747_run0Rows.map Grid.ofRows
private theorem box12112_18_gram747_run0_eq : (box12112_18_gram746_left.bind (run row12112Orientation.signs 5 0xb873b372b263b372b263)) = box12112_18_gram747_run0 := by decide +kernel

private theorem box12112_18_gram747_run : box12112_18_gram746_left.bind (run row12112Orientation.signs 5 0xb873b372b263b372b263) = box12112_18_gram747_run0 :=
  box12112_18_gram747_run0_eq

private def box12112_18_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram747_run0 0 0 2 8 (-80811193547058) false).map Grid.toRows)
private def box12112_18_gram747_left : Option (Grid 12) := box12112_18_gram747_leftRows.map Grid.ofRows
private theorem box12112_18_gram747_left_eq : splitChild? row12112Orientation.signs box12112_18_gram747_run0 0 0 2 8 (-80811193547058) false = box12112_18_gram747_left := by decide +kernel

private def box12112_18_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram747_run0 0 0 2 8 (-80811193547058) true).map Grid.toRows)
private def box12112_18_gram747_right : Option (Grid 12) := box12112_18_gram747_rightRows.map Grid.ofRows
private theorem box12112_18_gram747_right_eq : splitChild? row12112Orientation.signs box12112_18_gram747_run0 0 0 2 8 (-80811193547058) true = box12112_18_gram747_right := by decide +kernel

private def box12112_18_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram747_left.bind (run row12112Orientation.signs 4 0xb263b37272835382))).map Grid.toRows)
private def box12112_18_gram748_run0 : Option (Grid 12) := box12112_18_gram748_run0Rows.map Grid.ofRows
private theorem box12112_18_gram748_run0_eq : (box12112_18_gram747_left.bind (run row12112Orientation.signs 4 0xb263b37272835382)) = box12112_18_gram748_run0 := by decide +kernel

private theorem box12112_18_gram748_run : box12112_18_gram747_left.bind (run row12112Orientation.signs 4 0xb263b37272835382) = box12112_18_gram748_run0 :=
  box12112_18_gram748_run0_eq

private def box12112_18_gram748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram748_run0 0 0 2 3 (94670445582680) false).map Grid.toRows)
private def box12112_18_gram748_left : Option (Grid 12) := box12112_18_gram748_leftRows.map Grid.ofRows
private theorem box12112_18_gram748_left_eq : splitChild? row12112Orientation.signs box12112_18_gram748_run0 0 0 2 3 (94670445582680) false = box12112_18_gram748_left := by decide +kernel

private def box12112_18_gram748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram748_run0 0 0 2 3 (94670445582680) true).map Grid.toRows)
private def box12112_18_gram748_right : Option (Grid 12) := box12112_18_gram748_rightRows.map Grid.ofRows
private theorem box12112_18_gram748_right_eq : splitChild? row12112Orientation.signs box12112_18_gram748_run0 0 0 2 3 (94670445582680) true = box12112_18_gram748_right := by decide +kernel

private def box12112_18_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram748_left.bind (run row12112Orientation.signs 15 0xb1a5a194b5636582538291825182b372b172863265328132713251322130))).map Grid.toRows)
private def box12112_18_gram749_run0 : Option (Grid 12) := box12112_18_gram749_run0Rows.map Grid.ofRows
private theorem box12112_18_gram749_run0_eq : (box12112_18_gram748_left.bind (run row12112Orientation.signs 15 0xb1a5a194b5636582538291825182b372b172863265328132713251322130)) = box12112_18_gram749_run0 := by decide +kernel

private theorem box12112_18_gram749_run : box12112_18_gram748_left.bind (run row12112Orientation.signs 15 0xb1a5a194b5636582538291825182b372b172863265328132713251322130) = box12112_18_gram749_run0 :=
  box12112_18_gram749_run0_eq

def box12112_18_gram749 : Tree 12 := .close 15 0xb1a5a194b5636582538291825182b372b172863265328132713251322130
private theorem box12112_18_gram749_checked : box12112_18_gram749.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram748_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram749_run (by decide +kernel)

private def box12112_18_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram748_right.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b56391825182b3726532813251322130))).map Grid.toRows)
private def box12112_18_gram750_run0 : Option (Grid 12) := box12112_18_gram750_run0Rows.map Grid.ofRows
private theorem box12112_18_gram750_run0_eq : (box12112_18_gram748_right.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b56391825182b3726532813251322130)) = box12112_18_gram750_run0 := by decide +kernel

private theorem box12112_18_gram750_run : box12112_18_gram748_right.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b56391825182b3726532813251322130) = box12112_18_gram750_run0 :=
  box12112_18_gram750_run0_eq

def box12112_18_gram750 : Tree 12 := .close 13 0x21b7b1a5a19472837183b56391825182b3726532813251322130
private theorem box12112_18_gram750_checked : box12112_18_gram750.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram748_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram750_run (by decide +kernel)

def box12112_18_gram748 : Tree 12 := .split 4 0xb263b37272835382 2 3 (94670445582680) box12112_18_gram749 box12112_18_gram750
private theorem box12112_18_gram748_checked : box12112_18_gram748.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram747_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram748_run box12112_18_gram748_left_eq box12112_18_gram748_right_eq box12112_18_gram749_checked box12112_18_gram750_checked

private def box12112_18_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram747_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b563b2639182b38792867183b86365825382518286328132))).map Grid.toRows)
private def box12112_18_gram751_run0 : Option (Grid 12) := box12112_18_gram751_run0Rows.map Grid.ofRows
private theorem box12112_18_gram751_run0_eq : (box12112_18_gram747_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b563b2639182b38792867183b86365825382518286328132)) = box12112_18_gram751_run0 := by decide +kernel

private theorem box12112_18_gram751_run : box12112_18_gram747_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b563b2639182b38792867183b86365825382518286328132) = box12112_18_gram751_run0 :=
  box12112_18_gram751_run0_eq

def box12112_18_gram751 : Tree 12 := .close 15 0x21b7b1a5a194b563b2639182b38792867183b86365825382518286328132
private theorem box12112_18_gram751_checked : box12112_18_gram751.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram747_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram751_run (by decide +kernel)

def box12112_18_gram747 : Tree 12 := .split 5 0xb873b372b263b372b263 2 8 (-80811193547058) box12112_18_gram748 box12112_18_gram751
private theorem box12112_18_gram747_checked : box12112_18_gram747.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram746_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram747_run box12112_18_gram747_left_eq box12112_18_gram747_right_eq box12112_18_gram748_checked box12112_18_gram751_checked

private def box12112_18_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram746_right.bind (run row12112Orientation.signs 32 0xb387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b37265329286b2638063b37286328673b263763261326032))).map Grid.toRows)
private def box12112_18_gram752_run0 : Option (Grid 12) := box12112_18_gram752_run0Rows.map Grid.ofRows
private theorem box12112_18_gram752_run0_eq : (box12112_18_gram746_right.bind (run row12112Orientation.signs 32 0xb387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b37265329286b2638063b37286328673b263763261326032)) = box12112_18_gram752_run0 := by decide +kernel

private def box12112_18_gram752_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram752_run0.bind (run row12112Orientation.signs 10 0xb387b873b863b387b873b863b387b873b863b387))).map Grid.toRows)
private def box12112_18_gram752_run32 : Option (Grid 12) := box12112_18_gram752_run32Rows.map Grid.ofRows
private theorem box12112_18_gram752_run32_eq : (box12112_18_gram752_run0.bind (run row12112Orientation.signs 10 0xb387b873b863b387b873b863b387b873b863b387)) = box12112_18_gram752_run32 := by decide +kernel

private theorem box12112_18_gram752_run : box12112_18_gram746_right.bind (run row12112Orientation.signs 42 0xb387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b37265329286b2638063b37286328673b263763261326032) = box12112_18_gram752_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b37265329286b2638063b37286328673b263763261326032 box12112_18_gram752_run0_eq (box12112_18_gram752_run32_eq)

private def box12112_18_gram752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram752_run32 0 0 2 8 (-80811193547058) false).map Grid.toRows)
private def box12112_18_gram752_left : Option (Grid 12) := box12112_18_gram752_leftRows.map Grid.ofRows
private theorem box12112_18_gram752_left_eq : splitChild? row12112Orientation.signs box12112_18_gram752_run32 0 0 2 8 (-80811193547058) false = box12112_18_gram752_left := by decide +kernel

private def box12112_18_gram752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram752_run32 0 0 2 8 (-80811193547058) true).map Grid.toRows)
private def box12112_18_gram752_right : Option (Grid 12) := box12112_18_gram752_rightRows.map Grid.ofRows
private theorem box12112_18_gram752_right_eq : splitChild? row12112Orientation.signs box12112_18_gram752_run32 0 0 2 8 (-80811193547058) true = box12112_18_gram752_right := by decide +kernel

private def box12112_18_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram752_left.bind (run row12112Orientation.signs 32 0x42b342a3b2634263645343b2b372435142514321431051baa3b65496b1a54285a194b5a3b563b263a6539182b372b172a1528152a2b19571546140517521a32151baa3b6b1a5b563b263a653b372b172a352a1525461a25151baa3b6b1a5a285b563b263a653a182b372b172a251a3b6a8b5a285b873b863b563b263a653a182b372a251a3b6a8b5a19472837183b873b863b563b263658253829182518250828132))).map Grid.toRows)
private def box12112_18_gram753_run0 : Option (Grid 12) := box12112_18_gram753_run0Rows.map Grid.ofRows
private theorem box12112_18_gram753_run0_eq : (box12112_18_gram752_left.bind (run row12112Orientation.signs 32 0x42b342a3b2634263645343b2b372435142514321431051baa3b65496b1a54285a194b5a3b563b263a6539182b372b172a1528152a2b19571546140517521a32151baa3b6b1a5b563b263a653b372b172a352a1525461a25151baa3b6b1a5a285b563b263a653a182b372b172a251a3b6a8b5a285b873b863b563b263a653a182b372a251a3b6a8b5a19472837183b873b863b563b263658253829182518250828132)) = box12112_18_gram753_run0 := by decide +kernel

private def box12112_18_gram753_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram753_run0.bind (run row12112Orientation.signs 32 0x42b342a3b2634263645343b2b372435142514321431051baa3b65496b1a54285a194b5a3b563b263a6539182b372b172a1528152a2b19571546140517521a32151baa3b6b1a5b563b263a653b372b172a352a1525461a25151baa3b6b1a5a285b563))).map Grid.toRows)
private def box12112_18_gram753_run32 : Option (Grid 12) := box12112_18_gram753_run32Rows.map Grid.ofRows
private theorem box12112_18_gram753_run32_eq : (box12112_18_gram753_run0.bind (run row12112Orientation.signs 32 0x42b342a3b2634263645343b2b372435142514321431051baa3b65496b1a54285a194b5a3b563b263a6539182b372b172a1528152a2b19571546140517521a32151baa3b6b1a5b563b263a653b372b172a352a1525461a25151baa3b6b1a5a285b563)) = box12112_18_gram753_run32 := by decide +kernel

private def box12112_18_gram753_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram753_run32.bind (run row12112Orientation.signs 17 0x42b342a3b2634263645343b2b372435142514321431051baa3b65496b1a54285a194))).map Grid.toRows)
private def box12112_18_gram753_run64 : Option (Grid 12) := box12112_18_gram753_run64Rows.map Grid.ofRows
private theorem box12112_18_gram753_run64_eq : (box12112_18_gram753_run32.bind (run row12112Orientation.signs 17 0x42b342a3b2634263645343b2b372435142514321431051baa3b65496b1a54285a194)) = box12112_18_gram753_run64 := by decide +kernel

private theorem box12112_18_gram753_run : box12112_18_gram752_left.bind (run row12112Orientation.signs 81 0x42b342a3b2634263645343b2b372435142514321431051baa3b65496b1a54285a194b5a3b563b263a6539182b372b172a1528152a2b19571546140517521a32151baa3b6b1a5b563b263a653b372b172a352a1525461a25151baa3b6b1a5a285b563b263a653a182b372b172a251a3b6a8b5a285b873b863b563b263a653a182b372a251a3b6a8b5a19472837183b873b863b563b263658253829182518250828132) = box12112_18_gram753_run64 :=
  run_from_eq row12112Orientation.signs 32 49 0x42b342a3b2634263645343b2b372435142514321431051baa3b65496b1a54285a194b5a3b563b263a6539182b372b172a1528152a2b19571546140517521a32151baa3b6b1a5b563b263a653b372b172a352a1525461a25151baa3b6b1a5a285b563b263a653a182b372b172a251a3b6a8b5a285b873b863b563b263a653a182b372a251a3b6a8b5a19472837183b873b863b563b263658253829182518250828132 box12112_18_gram753_run0_eq (run_from_eq row12112Orientation.signs 32 17 0x42b342a3b2634263645343b2b372435142514321431051baa3b65496b1a54285a194b5a3b563b263a6539182b372b172a1528152a2b19571546140517521a32151baa3b6b1a5b563b263a653b372b172a352a1525461a25151baa3b6b1a5a285b563 box12112_18_gram753_run32_eq (box12112_18_gram753_run64_eq))

def box12112_18_gram753 : Tree 12 := .close 81 0x42b342a3b2634263645343b2b372435142514321431051baa3b65496b1a54285a194b5a3b563b263a6539182b372b172a1528152a2b19571546140517521a32151baa3b6b1a5b563b263a653b372b172a352a1525461a25151baa3b6b1a5a285b563b263a653a182b372b172a251a3b6a8b5a285b873b863b563b263a653a182b372a251a3b6a8b5a19472837183b873b863b563b263658253829182518250828132
private theorem box12112_18_gram753_checked : box12112_18_gram753.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram752_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram753_run (by decide +kernel)

private def box12112_18_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram752_right.bind (run row12112Orientation.signs 12 0x814242818461425154969586428584656582518286328132))).map Grid.toRows)
private def box12112_18_gram754_run0 : Option (Grid 12) := box12112_18_gram754_run0Rows.map Grid.ofRows
private theorem box12112_18_gram754_run0_eq : (box12112_18_gram752_right.bind (run row12112Orientation.signs 12 0x814242818461425154969586428584656582518286328132)) = box12112_18_gram754_run0 := by decide +kernel

private theorem box12112_18_gram754_run : box12112_18_gram752_right.bind (run row12112Orientation.signs 12 0x814242818461425154969586428584656582518286328132) = box12112_18_gram754_run0 :=
  box12112_18_gram754_run0_eq

def box12112_18_gram754 : Tree 12 := .close 12 0x814242818461425154969586428584656582518286328132
private theorem box12112_18_gram754_checked : box12112_18_gram754.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram752_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram754_run (by decide +kernel)

def box12112_18_gram752 : Tree 12 := .split 42 0xb387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b37265329286b2638063b37286328673b263763261326032 2 8 (-80811193547058) box12112_18_gram753 box12112_18_gram754
private theorem box12112_18_gram752_checked : box12112_18_gram752.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram746_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram752_run box12112_18_gram752_left_eq box12112_18_gram752_right_eq box12112_18_gram753_checked box12112_18_gram754_checked

def box12112_18_gram746 : Tree 12 := .split 4 0x7283728186528132 3 6 (28664644672305) box12112_18_gram747 box12112_18_gram752
private theorem box12112_18_gram746_checked : box12112_18_gram746.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram734_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram746_run box12112_18_gram746_left_eq box12112_18_gram746_right_eq box12112_18_gram747_checked box12112_18_gram752_checked

def box12112_18_gram734 : Tree 12 := .split 2 0xb1626132 2 8 (-92309950884087) box12112_18_gram735 box12112_18_gram746
private theorem box12112_18_gram734_checked : box12112_18_gram734.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram733_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram734_run box12112_18_gram734_left_eq box12112_18_gram734_right_eq box12112_18_gram735_checked box12112_18_gram746_checked

private def box12112_18_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram733_right.bind (run row12112Orientation.signs 4 0x91639362b1626132))).map Grid.toRows)
private def box12112_18_gram755_run0 : Option (Grid 12) := box12112_18_gram755_run0Rows.map Grid.ofRows
private theorem box12112_18_gram755_run0_eq : (box12112_18_gram733_right.bind (run row12112Orientation.signs 4 0x91639362b1626132)) = box12112_18_gram755_run0 := by decide +kernel

private theorem box12112_18_gram755_run : box12112_18_gram733_right.bind (run row12112Orientation.signs 4 0x91639362b1626132) = box12112_18_gram755_run0 :=
  box12112_18_gram755_run0_eq

private def box12112_18_gram755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram755_run0 0 0 2 8 (-92309950884087) false).map Grid.toRows)
private def box12112_18_gram755_left : Option (Grid 12) := box12112_18_gram755_leftRows.map Grid.ofRows
private theorem box12112_18_gram755_left_eq : splitChild? row12112Orientation.signs box12112_18_gram755_run0 0 0 2 8 (-92309950884087) false = box12112_18_gram755_left := by decide +kernel

private def box12112_18_gram755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram755_run0 0 0 2 8 (-92309950884087) true).map Grid.toRows)
private def box12112_18_gram755_right : Option (Grid 12) := box12112_18_gram755_rightRows.map Grid.ofRows
private theorem box12112_18_gram755_right_eq : splitChild? row12112Orientation.signs box12112_18_gram755_run0 0 0 2 8 (-92309950884087) true = box12112_18_gram755_right := by decide +kernel

private def box12112_18_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram755_left.bind (run row12112Orientation.signs 3 0x752172839271))).map Grid.toRows)
private def box12112_18_gram756_run0 : Option (Grid 12) := box12112_18_gram756_run0Rows.map Grid.ofRows
private theorem box12112_18_gram756_run0_eq : (box12112_18_gram755_left.bind (run row12112Orientation.signs 3 0x752172839271)) = box12112_18_gram756_run0 := by decide +kernel

private theorem box12112_18_gram756_run : box12112_18_gram755_left.bind (run row12112Orientation.signs 3 0x752172839271) = box12112_18_gram756_run0 :=
  box12112_18_gram756_run0_eq

private def box12112_18_gram756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram756_run0 0 0 3 6 (52482361949914) false).map Grid.toRows)
private def box12112_18_gram756_left : Option (Grid 12) := box12112_18_gram756_leftRows.map Grid.ofRows
private theorem box12112_18_gram756_left_eq : splitChild? row12112Orientation.signs box12112_18_gram756_run0 0 0 3 6 (52482361949914) false = box12112_18_gram756_left := by decide +kernel

private def box12112_18_gram756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram756_run0 0 0 3 6 (52482361949914) true).map Grid.toRows)
private def box12112_18_gram756_right : Option (Grid 12) := box12112_18_gram756_rightRows.map Grid.ofRows
private theorem box12112_18_gram756_right_eq : splitChild? row12112Orientation.signs box12112_18_gram756_run0 0 0 3 6 (52482361949914) true = box12112_18_gram756_right := by decide +kernel

private def box12112_18_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram756_left.bind (run row12112Orientation.signs 3 0x936292716132))).map Grid.toRows)
private def box12112_18_gram757_run0 : Option (Grid 12) := box12112_18_gram757_run0Rows.map Grid.ofRows
private theorem box12112_18_gram757_run0_eq : (box12112_18_gram756_left.bind (run row12112Orientation.signs 3 0x936292716132)) = box12112_18_gram757_run0 := by decide +kernel

private theorem box12112_18_gram757_run : box12112_18_gram756_left.bind (run row12112Orientation.signs 3 0x936292716132) = box12112_18_gram757_run0 :=
  box12112_18_gram757_run0_eq

private def box12112_18_gram757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram757_run0 0 0 2 8 (-103808708221116) false).map Grid.toRows)
private def box12112_18_gram757_left : Option (Grid 12) := box12112_18_gram757_leftRows.map Grid.ofRows
private theorem box12112_18_gram757_left_eq : splitChild? row12112Orientation.signs box12112_18_gram757_run0 0 0 2 8 (-103808708221116) false = box12112_18_gram757_left := by decide +kernel

private def box12112_18_gram757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram757_run0 0 0 2 8 (-103808708221116) true).map Grid.toRows)
private def box12112_18_gram757_right : Option (Grid 12) := box12112_18_gram757_rightRows.map Grid.ofRows
private theorem box12112_18_gram757_right_eq : splitChild? row12112Orientation.signs box12112_18_gram757_run0 0 0 2 8 (-103808708221116) true = box12112_18_gram757_right := by decide +kernel

private def box12112_18_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram757_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132))).map Grid.toRows)
private def box12112_18_gram758_run0 : Option (Grid 12) := box12112_18_gram758_run0Rows.map Grid.ofRows
private theorem box12112_18_gram758_run0_eq : (box12112_18_gram757_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132)) = box12112_18_gram758_run0 := by decide +kernel

private theorem box12112_18_gram758_run : box12112_18_gram757_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132) = box12112_18_gram758_run0 :=
  box12112_18_gram758_run0_eq

def box12112_18_gram758 : Tree 12 := .close 7 0x6194643040314321439191838132
private theorem box12112_18_gram758_checked : box12112_18_gram758.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram757_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram758_run (by decide +kernel)

private def box12112_18_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram757_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_18_gram759_run0 : Option (Grid 12) := box12112_18_gram759_run0Rows.map Grid.ofRows
private theorem box12112_18_gram759_run0_eq : (box12112_18_gram757_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_18_gram759_run0 := by decide +kernel

private theorem box12112_18_gram759_run : box12112_18_gram757_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_18_gram759_run0 :=
  box12112_18_gram759_run0_eq

private def box12112_18_gram759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram759_run0 0 0 2 3 (94670445582680) false).map Grid.toRows)
private def box12112_18_gram759_left : Option (Grid 12) := box12112_18_gram759_leftRows.map Grid.ofRows
private theorem box12112_18_gram759_left_eq : splitChild? row12112Orientation.signs box12112_18_gram759_run0 0 0 2 3 (94670445582680) false = box12112_18_gram759_left := by decide +kernel

private def box12112_18_gram759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram759_run0 0 0 2 3 (94670445582680) true).map Grid.toRows)
private def box12112_18_gram759_right : Option (Grid 12) := box12112_18_gram759_rightRows.map Grid.ofRows
private theorem box12112_18_gram759_right_eq : splitChild? row12112Orientation.signs box12112_18_gram759_run0 0 0 2 3 (94670445582680) true = box12112_18_gram759_right := by decide +kernel

private def box12112_18_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram759_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a19491837183b563b2635182b3726532813281307283b263538293628032))).map Grid.toRows)
private def box12112_18_gram760_run0 : Option (Grid 12) := box12112_18_gram760_run0Rows.map Grid.ofRows
private theorem box12112_18_gram760_run0_eq : (box12112_18_gram759_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a19491837183b563b2635182b3726532813281307283b263538293628032)) = box12112_18_gram760_run0 := by decide +kernel

private theorem box12112_18_gram760_run : box12112_18_gram759_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a19491837183b563b2635182b3726532813281307283b263538293628032) = box12112_18_gram760_run0 :=
  box12112_18_gram760_run0_eq

def box12112_18_gram760 : Tree 12 := .close 17 0x21b7b1a5a19491837183b563b2635182b3726532813281307283b263538293628032
private theorem box12112_18_gram760_checked : box12112_18_gram760.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram759_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram760_run (by decide +kernel)

private def box12112_18_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram759_right.bind (run row12112Orientation.signs 13 0x9164643043104063403143214391425191626132513260322130))).map Grid.toRows)
private def box12112_18_gram761_run0 : Option (Grid 12) := box12112_18_gram761_run0Rows.map Grid.ofRows
private theorem box12112_18_gram761_run0_eq : (box12112_18_gram759_right.bind (run row12112Orientation.signs 13 0x9164643043104063403143214391425191626132513260322130)) = box12112_18_gram761_run0 := by decide +kernel

private theorem box12112_18_gram761_run : box12112_18_gram759_right.bind (run row12112Orientation.signs 13 0x9164643043104063403143214391425191626132513260322130) = box12112_18_gram761_run0 :=
  box12112_18_gram761_run0_eq

def box12112_18_gram761 : Tree 12 := .close 13 0x9164643043104063403143214391425191626132513260322130
private theorem box12112_18_gram761_checked : box12112_18_gram761.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram759_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram761_run (by decide +kernel)

def box12112_18_gram759 : Tree 12 := .split 1 0x7285 2 3 (94670445582680) box12112_18_gram760 box12112_18_gram761
private theorem box12112_18_gram759_checked : box12112_18_gram759.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram757_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram759_run box12112_18_gram759_left_eq box12112_18_gram759_right_eq box12112_18_gram760_checked box12112_18_gram761_checked

def box12112_18_gram757 : Tree 12 := .split 3 0x936292716132 2 8 (-103808708221116) box12112_18_gram758 box12112_18_gram759
private theorem box12112_18_gram757_checked : box12112_18_gram757.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram756_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram757_run box12112_18_gram757_left_eq box12112_18_gram757_right_eq box12112_18_gram758_checked box12112_18_gram759_checked

private def box12112_18_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram756_right.bind (run row12112Orientation.signs 11 0x40314210439140319362439192719362916261326032))).map Grid.toRows)
private def box12112_18_gram762_run0 : Option (Grid 12) := box12112_18_gram762_run0Rows.map Grid.ofRows
private theorem box12112_18_gram762_run0_eq : (box12112_18_gram756_right.bind (run row12112Orientation.signs 11 0x40314210439140319362439192719362916261326032)) = box12112_18_gram762_run0 := by decide +kernel

private theorem box12112_18_gram762_run : box12112_18_gram756_right.bind (run row12112Orientation.signs 11 0x40314210439140319362439192719362916261326032) = box12112_18_gram762_run0 :=
  box12112_18_gram762_run0_eq

private def box12112_18_gram762_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram762_run0 0 0 2 8 (-103808708221116) false).map Grid.toRows)
private def box12112_18_gram762_left : Option (Grid 12) := box12112_18_gram762_leftRows.map Grid.ofRows
private theorem box12112_18_gram762_left_eq : splitChild? row12112Orientation.signs box12112_18_gram762_run0 0 0 2 8 (-103808708221116) false = box12112_18_gram762_left := by decide +kernel

private def box12112_18_gram762_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram762_run0 0 0 2 8 (-103808708221116) true).map Grid.toRows)
private def box12112_18_gram762_right : Option (Grid 12) := box12112_18_gram762_rightRows.map Grid.ofRows
private theorem box12112_18_gram762_right_eq : splitChild? row12112Orientation.signs box12112_18_gram762_run0 0 0 2 8 (-103808708221116) true = box12112_18_gram762_right := by decide +kernel

private def box12112_18_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram762_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132))).map Grid.toRows)
private def box12112_18_gram763_run0 : Option (Grid 12) := box12112_18_gram763_run0Rows.map Grid.ofRows
private theorem box12112_18_gram763_run0_eq : (box12112_18_gram762_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132)) = box12112_18_gram763_run0 := by decide +kernel

private theorem box12112_18_gram763_run : box12112_18_gram762_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132) = box12112_18_gram763_run0 :=
  box12112_18_gram763_run0_eq

def box12112_18_gram763 : Tree 12 := .close 7 0x6194643040314321439191838132
private theorem box12112_18_gram763_checked : box12112_18_gram763.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram762_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram763_run (by decide +kernel)

private def box12112_18_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram762_right.bind (run row12112Orientation.signs 7 0xb387b860b063b387b8607285b063))).map Grid.toRows)
private def box12112_18_gram764_run0 : Option (Grid 12) := box12112_18_gram764_run0Rows.map Grid.ofRows
private theorem box12112_18_gram764_run0_eq : (box12112_18_gram762_right.bind (run row12112Orientation.signs 7 0xb387b860b063b387b8607285b063)) = box12112_18_gram764_run0 := by decide +kernel

private theorem box12112_18_gram764_run : box12112_18_gram762_right.bind (run row12112Orientation.signs 7 0xb387b860b063b387b8607285b063) = box12112_18_gram764_run0 :=
  box12112_18_gram764_run0_eq

private def box12112_18_gram764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram764_run0 0 0 2 3 (94670445582680) false).map Grid.toRows)
private def box12112_18_gram764_left : Option (Grid 12) := box12112_18_gram764_leftRows.map Grid.ofRows
private theorem box12112_18_gram764_left_eq : splitChild? row12112Orientation.signs box12112_18_gram764_run0 0 0 2 3 (94670445582680) false = box12112_18_gram764_left := by decide +kernel

private def box12112_18_gram764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram764_run0 0 0 2 3 (94670445582680) true).map Grid.toRows)
private def box12112_18_gram764_right : Option (Grid 12) := box12112_18_gram764_rightRows.map Grid.ofRows
private theorem box12112_18_gram764_right_eq : splitChild? row12112Orientation.signs box12112_18_gram764_run0 0 0 2 3 (94670445582680) true = box12112_18_gram764_right := by decide +kernel

private def box12112_18_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram764_left.bind (run row12112Orientation.signs 32 0x71b6b1a5a19461947183b563a9825182b372b172763265326432813271329261a2514321813051204210a1947283b26342535382508291626132513280322130))).map Grid.toRows)
private def box12112_18_gram765_run0 : Option (Grid 12) := box12112_18_gram765_run0Rows.map Grid.ofRows
private theorem box12112_18_gram765_run0_eq : (box12112_18_gram764_left.bind (run row12112Orientation.signs 32 0x71b6b1a5a19461947183b563a9825182b372b172763265326432813271329261a2514321813051204210a1947283b26342535382508291626132513280322130)) = box12112_18_gram765_run0 := by decide +kernel

private theorem box12112_18_gram765_run : box12112_18_gram764_left.bind (run row12112Orientation.signs 32 0x71b6b1a5a19461947183b563a9825182b372b172763265326432813271329261a2514321813051204210a1947283b26342535382508291626132513280322130) = box12112_18_gram765_run0 :=
  box12112_18_gram765_run0_eq

def box12112_18_gram765 : Tree 12 := .close 32 0x71b6b1a5a19461947183b563a9825182b372b172763265326432813271329261a2514321813051204210a1947283b26342535382508291626132513280322130
private theorem box12112_18_gram765_checked : box12112_18_gram765.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram764_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram765_run (by decide +kernel)

private def box12112_18_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram764_right.bind (run row12112Orientation.signs 18 0x916464324261432164304230421061944063643261326032403143214210321042532130))).map Grid.toRows)
private def box12112_18_gram766_run0 : Option (Grid 12) := box12112_18_gram766_run0Rows.map Grid.ofRows
private theorem box12112_18_gram766_run0_eq : (box12112_18_gram764_right.bind (run row12112Orientation.signs 18 0x916464324261432164304230421061944063643261326032403143214210321042532130)) = box12112_18_gram766_run0 := by decide +kernel

private theorem box12112_18_gram766_run : box12112_18_gram764_right.bind (run row12112Orientation.signs 18 0x916464324261432164304230421061944063643261326032403143214210321042532130) = box12112_18_gram766_run0 :=
  box12112_18_gram766_run0_eq

def box12112_18_gram766 : Tree 12 := .close 18 0x916464324261432164304230421061944063643261326032403143214210321042532130
private theorem box12112_18_gram766_checked : box12112_18_gram766.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram764_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram766_run (by decide +kernel)

def box12112_18_gram764 : Tree 12 := .split 7 0xb387b860b063b387b8607285b063 2 3 (94670445582680) box12112_18_gram765 box12112_18_gram766
private theorem box12112_18_gram764_checked : box12112_18_gram764.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram762_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram764_run box12112_18_gram764_left_eq box12112_18_gram764_right_eq box12112_18_gram765_checked box12112_18_gram766_checked

def box12112_18_gram762 : Tree 12 := .split 11 0x40314210439140319362439192719362916261326032 2 8 (-103808708221116) box12112_18_gram763 box12112_18_gram764
private theorem box12112_18_gram762_checked : box12112_18_gram762.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram756_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram762_run box12112_18_gram762_left_eq box12112_18_gram762_right_eq box12112_18_gram763_checked box12112_18_gram764_checked

def box12112_18_gram756 : Tree 12 := .split 3 0x752172839271 3 6 (52482361949914) box12112_18_gram757 box12112_18_gram762
private theorem box12112_18_gram756_checked : box12112_18_gram756.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram755_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram756_run box12112_18_gram756_left_eq box12112_18_gram756_right_eq box12112_18_gram757_checked box12112_18_gram762_checked

private def box12112_18_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram755_right.bind (run row12112Orientation.signs 15 0x5386928676837283b2636582b3728632728186214285b263518286528132))).map Grid.toRows)
private def box12112_18_gram767_run0 : Option (Grid 12) := box12112_18_gram767_run0Rows.map Grid.ofRows
private theorem box12112_18_gram767_run0_eq : (box12112_18_gram755_right.bind (run row12112Orientation.signs 15 0x5386928676837283b2636582b3728632728186214285b263518286528132)) = box12112_18_gram767_run0 := by decide +kernel

private theorem box12112_18_gram767_run : box12112_18_gram755_right.bind (run row12112Orientation.signs 15 0x5386928676837283b2636582b3728632728186214285b263518286528132) = box12112_18_gram767_run0 :=
  box12112_18_gram767_run0_eq

private def box12112_18_gram767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram767_run0 0 0 3 6 (52482361949914) false).map Grid.toRows)
private def box12112_18_gram767_left : Option (Grid 12) := box12112_18_gram767_leftRows.map Grid.ofRows
private theorem box12112_18_gram767_left_eq : splitChild? row12112Orientation.signs box12112_18_gram767_run0 0 0 3 6 (52482361949914) false = box12112_18_gram767_left := by decide +kernel

private def box12112_18_gram767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram767_run0 0 0 3 6 (52482361949914) true).map Grid.toRows)
private def box12112_18_gram767_right : Option (Grid 12) := box12112_18_gram767_rightRows.map Grid.ofRows
private theorem box12112_18_gram767_right_eq : splitChild? row12112Orientation.signs box12112_18_gram767_run0 0 0 3 6 (52482361949914) true = box12112_18_gram767_right := by decide +kernel

private def box12112_18_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram767_left.bind (run row12112Orientation.signs 26 0xa285b372b172a8b5b873b863b563b263b37265325386b263b37265325386b26372636532b387538676837183b8638163b3726132))).map Grid.toRows)
private def box12112_18_gram768_run0 : Option (Grid 12) := box12112_18_gram768_run0Rows.map Grid.ofRows
private theorem box12112_18_gram768_run0_eq : (box12112_18_gram767_left.bind (run row12112Orientation.signs 26 0xa285b372b172a8b5b873b863b563b263b37265325386b263b37265325386b26372636532b387538676837183b8638163b3726132)) = box12112_18_gram768_run0 := by decide +kernel

private theorem box12112_18_gram768_run : box12112_18_gram767_left.bind (run row12112Orientation.signs 26 0xa285b372b172a8b5b873b863b563b263b37265325386b263b37265325386b26372636532b387538676837183b8638163b3726132) = box12112_18_gram768_run0 :=
  box12112_18_gram768_run0_eq

private def box12112_18_gram768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram768_run0 0 0 2 8 (-80811193547058) false).map Grid.toRows)
private def box12112_18_gram768_left : Option (Grid 12) := box12112_18_gram768_leftRows.map Grid.ofRows
private theorem box12112_18_gram768_left_eq : splitChild? row12112Orientation.signs box12112_18_gram768_run0 0 0 2 8 (-80811193547058) false = box12112_18_gram768_left := by decide +kernel

private def box12112_18_gram768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram768_run0 0 0 2 8 (-80811193547058) true).map Grid.toRows)
private def box12112_18_gram768_right : Option (Grid 12) := box12112_18_gram768_rightRows.map Grid.ofRows
private theorem box12112_18_gram768_right_eq : splitChild? row12112Orientation.signs box12112_18_gram768_run0 0 0 2 8 (-80811193547058) true = box12112_18_gram768_right := by decide +kernel

private def box12112_18_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram768_left.bind (run row12112Orientation.signs 19 0x21b7b1a5a15471838152546151ba54969586b1a5a1947283b5636582538291825182a1528132))).map Grid.toRows)
private def box12112_18_gram769_run0 : Option (Grid 12) := box12112_18_gram769_run0Rows.map Grid.ofRows
private theorem box12112_18_gram769_run0_eq : (box12112_18_gram768_left.bind (run row12112Orientation.signs 19 0x21b7b1a5a15471838152546151ba54969586b1a5a1947283b5636582538291825182a1528132)) = box12112_18_gram769_run0 := by decide +kernel

private theorem box12112_18_gram769_run : box12112_18_gram768_left.bind (run row12112Orientation.signs 19 0x21b7b1a5a15471838152546151ba54969586b1a5a1947283b5636582538291825182a1528132) = box12112_18_gram769_run0 :=
  box12112_18_gram769_run0_eq

def box12112_18_gram769 : Tree 12 := .close 19 0x21b7b1a5a15471838152546151ba54969586b1a5a1947283b5636582538291825182a1528132
private theorem box12112_18_gram769_checked : box12112_18_gram769.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram768_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram769_run (by decide +kernel)

private def box12112_18_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram768_right.bind (run row12112Orientation.signs 11 0x21b7b1a5a1947183b563658263829182518286328132))).map Grid.toRows)
private def box12112_18_gram770_run0 : Option (Grid 12) := box12112_18_gram770_run0Rows.map Grid.ofRows
private theorem box12112_18_gram770_run0_eq : (box12112_18_gram768_right.bind (run row12112Orientation.signs 11 0x21b7b1a5a1947183b563658263829182518286328132)) = box12112_18_gram770_run0 := by decide +kernel

private theorem box12112_18_gram770_run : box12112_18_gram768_right.bind (run row12112Orientation.signs 11 0x21b7b1a5a1947183b563658263829182518286328132) = box12112_18_gram770_run0 :=
  box12112_18_gram770_run0_eq

def box12112_18_gram770 : Tree 12 := .close 11 0x21b7b1a5a1947183b563658263829182518286328132
private theorem box12112_18_gram770_checked : box12112_18_gram770.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram768_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram770_run (by decide +kernel)

def box12112_18_gram768 : Tree 12 := .split 26 0xa285b372b172a8b5b873b863b563b263b37265325386b263b37265325386b26372636532b387538676837183b8638163b3726132 2 8 (-80811193547058) box12112_18_gram769 box12112_18_gram770
private theorem box12112_18_gram768_checked : box12112_18_gram768.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram767_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram768_run box12112_18_gram768_left_eq box12112_18_gram768_right_eq box12112_18_gram769_checked box12112_18_gram770_checked

private def box12112_18_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram767_right.bind (run row12112Orientation.signs 31 0xb1a4a182b172b432a2514321a8b5a1947183b863b563b2637263b37291626532513243919386538692867683b263826372638163b3729162863265326132))).map Grid.toRows)
private def box12112_18_gram771_run0 : Option (Grid 12) := box12112_18_gram771_run0Rows.map Grid.ofRows
private theorem box12112_18_gram771_run0_eq : (box12112_18_gram767_right.bind (run row12112Orientation.signs 31 0xb1a4a182b172b432a2514321a8b5a1947183b863b563b2637263b37291626532513243919386538692867683b263826372638163b3729162863265326132)) = box12112_18_gram771_run0 := by decide +kernel

private theorem box12112_18_gram771_run : box12112_18_gram767_right.bind (run row12112Orientation.signs 31 0xb1a4a182b172b432a2514321a8b5a1947183b863b563b2637263b37291626532513243919386538692867683b263826372638163b3729162863265326132) = box12112_18_gram771_run0 :=
  box12112_18_gram771_run0_eq

def box12112_18_gram771 : Tree 12 := .close 31 0xb1a4a182b172b432a2514321a8b5a1947183b863b563b2637263b37291626532513243919386538692867683b263826372638163b3729162863265326132
private theorem box12112_18_gram771_checked : box12112_18_gram771.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram767_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram771_run (by decide +kernel)

def box12112_18_gram767 : Tree 12 := .split 15 0x5386928676837283b2636582b3728632728186214285b263518286528132 3 6 (52482361949914) box12112_18_gram768 box12112_18_gram771
private theorem box12112_18_gram767_checked : box12112_18_gram767.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram755_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram767_run box12112_18_gram767_left_eq box12112_18_gram767_right_eq box12112_18_gram768_checked box12112_18_gram771_checked

def box12112_18_gram755 : Tree 12 := .split 4 0x91639362b1626132 2 8 (-92309950884087) box12112_18_gram756 box12112_18_gram767
private theorem box12112_18_gram755_checked : box12112_18_gram755.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram733_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram755_run box12112_18_gram755_left_eq box12112_18_gram755_right_eq box12112_18_gram756_checked box12112_18_gram767_checked

def box12112_18_gram733 : Tree 12 := .split 2 0x92717283 3 6 (40573503311110) box12112_18_gram734 box12112_18_gram755
private theorem box12112_18_gram733_checked : box12112_18_gram733.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram732_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram733_run box12112_18_gram733_left_eq box12112_18_gram733_right_eq box12112_18_gram734_checked box12112_18_gram755_checked

private def box12112_18_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram732_right.bind (run row12112Orientation.signs 9 0x432043854285842142858163618286528132))).map Grid.toRows)
private def box12112_18_gram772_run0 : Option (Grid 12) := box12112_18_gram772_run0Rows.map Grid.ofRows
private theorem box12112_18_gram772_run0_eq : (box12112_18_gram732_right.bind (run row12112Orientation.signs 9 0x432043854285842142858163618286528132)) = box12112_18_gram772_run0 := by decide +kernel

private theorem box12112_18_gram772_run : box12112_18_gram732_right.bind (run row12112Orientation.signs 9 0x432043854285842142858163618286528132) = box12112_18_gram772_run0 :=
  box12112_18_gram772_run0_eq

def box12112_18_gram772 : Tree 12 := .close 9 0x432043854285842142858163618286528132
private theorem box12112_18_gram772_checked : box12112_18_gram772.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram732_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram772_run (by decide +kernel)

def box12112_18_gram732 : Tree 12 := .split 5 0x51325120506265326032 2 8 (-69312436210029) box12112_18_gram733 box12112_18_gram772
theorem box12112_18_gram732_checked : box12112_18_gram732.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram731_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram732_run box12112_18_gram732_left_eq box12112_18_gram732_right_eq box12112_18_gram733_checked box12112_18_gram772_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
