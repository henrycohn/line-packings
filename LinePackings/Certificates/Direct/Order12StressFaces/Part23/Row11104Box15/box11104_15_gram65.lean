module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box15.Bounds

/-! # Gram checks for row 11104 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11104_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram64_left.bind (run row11104Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11104_15_gram65_run0 : Option (Grid 12) := box11104_15_gram65_run0Rows.map Grid.ofRows
private theorem box11104_15_gram65_run0_eq : (box11104_15_gram64_left.bind (run row11104Orientation.signs 1 0x4031)) = box11104_15_gram65_run0 := by decide +kernel

private theorem box11104_15_gram65_run : box11104_15_gram64_left.bind (run row11104Orientation.signs 1 0x4031) = box11104_15_gram65_run0 :=
  box11104_15_gram65_run0_eq

private def box11104_15_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram65_run0 0 0 3 6 (80498146851202) false).map Grid.toRows)
private def box11104_15_gram65_left : Option (Grid 12) := box11104_15_gram65_leftRows.map Grid.ofRows
private theorem box11104_15_gram65_left_eq : splitChild? row11104Orientation.signs box11104_15_gram65_run0 0 0 3 6 (80498146851202) false = box11104_15_gram65_left := by decide +kernel

private def box11104_15_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram65_run0 0 0 3 6 (80498146851202) true).map Grid.toRows)
private def box11104_15_gram65_right : Option (Grid 12) := box11104_15_gram65_rightRows.map Grid.ofRows
private theorem box11104_15_gram65_right_eq : splitChild? row11104Orientation.signs box11104_15_gram65_run0 0 0 3 6 (80498146851202) true = box11104_15_gram65_right := by decide +kernel

private def box11104_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram65_left.bind (run row11104Orientation.signs 4 0x8763706360436031))).map Grid.toRows)
private def box11104_15_gram66_run0 : Option (Grid 12) := box11104_15_gram66_run0Rows.map Grid.ofRows
private theorem box11104_15_gram66_run0_eq : (box11104_15_gram65_left.bind (run row11104Orientation.signs 4 0x8763706360436031)) = box11104_15_gram66_run0 := by decide +kernel

private theorem box11104_15_gram66_run : box11104_15_gram65_left.bind (run row11104Orientation.signs 4 0x8763706360436031) = box11104_15_gram66_run0 :=
  box11104_15_gram66_run0_eq

private def box11104_15_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram66_run0 0 0 3 4 (39396067590814) false).map Grid.toRows)
private def box11104_15_gram66_left : Option (Grid 12) := box11104_15_gram66_leftRows.map Grid.ofRows
private theorem box11104_15_gram66_left_eq : splitChild? row11104Orientation.signs box11104_15_gram66_run0 0 0 3 4 (39396067590814) false = box11104_15_gram66_left := by decide +kernel

private def box11104_15_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram66_run0 0 0 3 4 (39396067590814) true).map Grid.toRows)
private def box11104_15_gram66_right : Option (Grid 12) := box11104_15_gram66_rightRows.map Grid.ofRows
private theorem box11104_15_gram66_right_eq : splitChild? row11104Orientation.signs box11104_15_gram66_run0 0 0 3 4 (39396067590814) true = box11104_15_gram66_right := by decide +kernel

private def box11104_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram66_left.bind (run row11104Orientation.signs 18 0xb4838043b5938493958395437543b3979764936491647463654391436143604340317430))).map Grid.toRows)
private def box11104_15_gram67_run0 : Option (Grid 12) := box11104_15_gram67_run0Rows.map Grid.ofRows
private theorem box11104_15_gram67_run0_eq : (box11104_15_gram66_left.bind (run row11104Orientation.signs 18 0xb4838043b5938493958395437543b3979764936491647463654391436143604340317430)) = box11104_15_gram67_run0 := by decide +kernel

private theorem box11104_15_gram67_run : box11104_15_gram66_left.bind (run row11104Orientation.signs 18 0xb4838043b5938493958395437543b3979764936491647463654391436143604340317430) = box11104_15_gram67_run0 :=
  box11104_15_gram67_run0_eq

private def box11104_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram67_run0 0 0 3 6 (75435969361442) false).map Grid.toRows)
private def box11104_15_gram67_left : Option (Grid 12) := box11104_15_gram67_leftRows.map Grid.ofRows
private theorem box11104_15_gram67_left_eq : splitChild? row11104Orientation.signs box11104_15_gram67_run0 0 0 3 6 (75435969361442) false = box11104_15_gram67_left := by decide +kernel

private def box11104_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram67_run0 0 0 3 6 (75435969361442) true).map Grid.toRows)
private def box11104_15_gram67_right : Option (Grid 12) := box11104_15_gram67_rightRows.map Grid.ofRows
private theorem box11104_15_gram67_right_eq : splitChild? row11104Orientation.signs box11104_15_gram67_run0 0 0 3 6 (75435969361442) true = box11104_15_gram67_right := by decide +kernel

private def box11104_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram67_left.bind (run row11104Orientation.signs 27 0x75b8b573876375638643653287903260849390316031752121702140b397976493649164746372637163516370636143604360313260))).map Grid.toRows)
private def box11104_15_gram68_run0 : Option (Grid 12) := box11104_15_gram68_run0Rows.map Grid.ofRows
private theorem box11104_15_gram68_run0_eq : (box11104_15_gram67_left.bind (run row11104Orientation.signs 27 0x75b8b573876375638643653287903260849390316031752121702140b397976493649164746372637163516370636143604360313260)) = box11104_15_gram68_run0 := by decide +kernel

private theorem box11104_15_gram68_run : box11104_15_gram67_left.bind (run row11104Orientation.signs 27 0x75b8b573876375638643653287903260849390316031752121702140b397976493649164746372637163516370636143604360313260) = box11104_15_gram68_run0 :=
  box11104_15_gram68_run0_eq

private def box11104_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram68_run0 0 0 3 4 (34636219772208) false).map Grid.toRows)
private def box11104_15_gram68_left : Option (Grid 12) := box11104_15_gram68_leftRows.map Grid.ofRows
private theorem box11104_15_gram68_left_eq : splitChild? row11104Orientation.signs box11104_15_gram68_run0 0 0 3 4 (34636219772208) false = box11104_15_gram68_left := by decide +kernel

private def box11104_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram68_run0 0 0 3 4 (34636219772208) true).map Grid.toRows)
private def box11104_15_gram68_right : Option (Grid 12) := box11104_15_gram68_rightRows.map Grid.ofRows
private theorem box11104_15_gram68_right_eq : splitChild? row11104Orientation.signs box11104_15_gram68_run0 0 0 3 4 (34636219772208) true = box11104_15_gram68_right := by decide +kernel

private def box11104_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram68_left.bind (run row11104Orientation.signs 27 0x21b7b197b28582548493726342638243914332603240214054bab497976493648493b183b57374634263716340638143614360434031))).map Grid.toRows)
private def box11104_15_gram69_run0 : Option (Grid 12) := box11104_15_gram69_run0Rows.map Grid.ofRows
private theorem box11104_15_gram69_run0_eq : (box11104_15_gram68_left.bind (run row11104Orientation.signs 27 0x21b7b197b28582548493726342638243914332603240214054bab497976493648493b183b57374634263716340638143614360434031)) = box11104_15_gram69_run0 := by decide +kernel

private theorem box11104_15_gram69_run : box11104_15_gram68_left.bind (run row11104Orientation.signs 27 0x21b7b197b28582548493726342638243914332603240214054bab497976493648493b183b57374634263716340638143614360434031) = box11104_15_gram69_run0 :=
  box11104_15_gram69_run0_eq

def box11104_15_gram69 : Tree 12 := .close 27 0x21b7b197b28582548493726342638243914332603240214054bab497976493648493b183b57374634263716340638143614360434031
private theorem box11104_15_gram69_checked : box11104_15_gram69.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram68_left = true :=
  Tree.checkToFrom_close_eq box11104_15_gram69_run (by decide +kernel)

private def box11104_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram68_right.bind (run row11104Orientation.signs 15 0x75a4756354636532324054baa7b953b8b497b39797649364746342634031))).map Grid.toRows)
private def box11104_15_gram70_run0 : Option (Grid 12) := box11104_15_gram70_run0Rows.map Grid.ofRows
private theorem box11104_15_gram70_run0_eq : (box11104_15_gram68_right.bind (run row11104Orientation.signs 15 0x75a4756354636532324054baa7b953b8b497b39797649364746342634031)) = box11104_15_gram70_run0 := by decide +kernel

private theorem box11104_15_gram70_run : box11104_15_gram68_right.bind (run row11104Orientation.signs 15 0x75a4756354636532324054baa7b953b8b497b39797649364746342634031) = box11104_15_gram70_run0 :=
  box11104_15_gram70_run0_eq

def box11104_15_gram70 : Tree 12 := .close 15 0x75a4756354636532324054baa7b953b8b497b39797649364746342634031
private theorem box11104_15_gram70_checked : box11104_15_gram70.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram68_right = true :=
  Tree.checkToFrom_close_eq box11104_15_gram70_run (by decide +kernel)

def box11104_15_gram68 : Tree 12 := .split 27 0x75b8b573876375638643653287903260849390316031752121702140b397976493649164746372637163516370636143604360313260 3 4 (34636219772208) box11104_15_gram69 box11104_15_gram70
private theorem box11104_15_gram68_checked : box11104_15_gram68.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram67_left = true :=
  Tree.checkToFrom_split_eq box11104_15_gram68_run box11104_15_gram68_left_eq box11104_15_gram68_right_eq box11104_15_gram69_checked box11104_15_gram70_checked

private def box11104_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram67_right.bind (run row11104Orientation.signs 32 0x54bab57375b8b57387638643879075b88493b5737563904365329031752121703260214075b8b497b3979764876493648763746372637163516370638643604360313260))).map Grid.toRows)
private def box11104_15_gram71_run0 : Option (Grid 12) := box11104_15_gram71_run0Rows.map Grid.ofRows
private theorem box11104_15_gram71_run0_eq : (box11104_15_gram67_right.bind (run row11104Orientation.signs 32 0x54bab57375b8b57387638643879075b88493b5737563904365329031752121703260214075b8b497b3979764876493648763746372637163516370638643604360313260)) = box11104_15_gram71_run0 := by decide +kernel

private def box11104_15_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram71_run0.bind (run row11104Orientation.signs 2 0x54bab573))).map Grid.toRows)
private def box11104_15_gram71_run32 : Option (Grid 12) := box11104_15_gram71_run32Rows.map Grid.ofRows
private theorem box11104_15_gram71_run32_eq : (box11104_15_gram71_run0.bind (run row11104Orientation.signs 2 0x54bab573)) = box11104_15_gram71_run32 := by decide +kernel

private theorem box11104_15_gram71_run : box11104_15_gram67_right.bind (run row11104Orientation.signs 34 0x54bab57375b8b57387638643879075b88493b5737563904365329031752121703260214075b8b497b3979764876493648763746372637163516370638643604360313260) = box11104_15_gram71_run32 :=
  run_from_eq row11104Orientation.signs 32 2 0x54bab57375b8b57387638643879075b88493b5737563904365329031752121703260214075b8b497b3979764876493648763746372637163516370638643604360313260 box11104_15_gram71_run0_eq (box11104_15_gram71_run32_eq)

private def box11104_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram71_run32 0 0 3 4 (34636219772208) false).map Grid.toRows)
private def box11104_15_gram71_left : Option (Grid 12) := box11104_15_gram71_leftRows.map Grid.ofRows
private theorem box11104_15_gram71_left_eq : splitChild? row11104Orientation.signs box11104_15_gram71_run32 0 0 3 4 (34636219772208) false = box11104_15_gram71_left := by decide +kernel

private def box11104_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram71_run32 0 0 3 4 (34636219772208) true).map Grid.toRows)
private def box11104_15_gram71_right : Option (Grid 12) := box11104_15_gram71_rightRows.map Grid.ofRows
private theorem box11104_15_gram71_right_eq : splitChild? row11104Orientation.signs box11104_15_gram71_run32 0 0 3 4 (34636219772208) true = box11104_15_gram71_right := by decide +kernel

private def box11104_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram71_left.bind (run row11104Orientation.signs 32 0x21b7b285b1a48254a154b483b183726382435143b3422170326054baa197b285825484938193b483b57375637263426382436532726160313260324054baa7b953b8b497b3979764936474638143614360434031))).map Grid.toRows)
private def box11104_15_gram72_run0 : Option (Grid 12) := box11104_15_gram72_run0Rows.map Grid.ofRows
private theorem box11104_15_gram72_run0_eq : (box11104_15_gram71_left.bind (run row11104Orientation.signs 32 0x21b7b285b1a48254a154b483b183726382435143b3422170326054baa197b285825484938193b483b57375637263426382436532726160313260324054baa7b953b8b497b3979764936474638143614360434031)) = box11104_15_gram72_run0 := by decide +kernel

private def box11104_15_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram72_run0.bind (run row11104Orientation.signs 10 0x21b7b285b1a48254a154b483b183726382435143))).map Grid.toRows)
private def box11104_15_gram72_run32 : Option (Grid 12) := box11104_15_gram72_run32Rows.map Grid.ofRows
private theorem box11104_15_gram72_run32_eq : (box11104_15_gram72_run0.bind (run row11104Orientation.signs 10 0x21b7b285b1a48254a154b483b183726382435143)) = box11104_15_gram72_run32 := by decide +kernel

private theorem box11104_15_gram72_run : box11104_15_gram71_left.bind (run row11104Orientation.signs 42 0x21b7b285b1a48254a154b483b183726382435143b3422170326054baa197b285825484938193b483b57375637263426382436532726160313260324054baa7b953b8b497b3979764936474638143614360434031) = box11104_15_gram72_run32 :=
  run_from_eq row11104Orientation.signs 32 10 0x21b7b285b1a48254a154b483b183726382435143b3422170326054baa197b285825484938193b483b57375637263426382436532726160313260324054baa7b953b8b497b3979764936474638143614360434031 box11104_15_gram72_run0_eq (box11104_15_gram72_run32_eq)

def box11104_15_gram72 : Tree 12 := .close 42 0x21b7b285b1a48254a154b483b183726382435143b3422170326054baa197b285825484938193b483b57375637263426382436532726160313260324054baa7b953b8b497b3979764936474638143614360434031
private theorem box11104_15_gram72_checked : box11104_15_gram72.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram71_left = true :=
  Tree.checkToFrom_close_eq box11104_15_gram72_run (by decide +kernel)

private def box11104_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram71_right.bind (run row11104Orientation.signs 23 0x217575a4546372635163514365323240214054baa7b953b8b597b497b39797649364746342637163954361434031))).map Grid.toRows)
private def box11104_15_gram73_run0 : Option (Grid 12) := box11104_15_gram73_run0Rows.map Grid.ofRows
private theorem box11104_15_gram73_run0_eq : (box11104_15_gram71_right.bind (run row11104Orientation.signs 23 0x217575a4546372635163514365323240214054baa7b953b8b597b497b39797649364746342637163954361434031)) = box11104_15_gram73_run0 := by decide +kernel

private theorem box11104_15_gram73_run : box11104_15_gram71_right.bind (run row11104Orientation.signs 23 0x217575a4546372635163514365323240214054baa7b953b8b597b497b39797649364746342637163954361434031) = box11104_15_gram73_run0 :=
  box11104_15_gram73_run0_eq

def box11104_15_gram73 : Tree 12 := .close 23 0x217575a4546372635163514365323240214054baa7b953b8b597b497b39797649364746342637163954361434031
private theorem box11104_15_gram73_checked : box11104_15_gram73.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram71_right = true :=
  Tree.checkToFrom_close_eq box11104_15_gram73_run (by decide +kernel)

def box11104_15_gram71 : Tree 12 := .split 34 0x54bab57375b8b57387638643879075b88493b5737563904365329031752121703260214075b8b497b3979764876493648763746372637163516370638643604360313260 3 4 (34636219772208) box11104_15_gram72 box11104_15_gram73
private theorem box11104_15_gram71_checked : box11104_15_gram71.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram67_right = true :=
  Tree.checkToFrom_split_eq box11104_15_gram71_run box11104_15_gram71_left_eq box11104_15_gram71_right_eq box11104_15_gram72_checked box11104_15_gram73_checked

def box11104_15_gram67 : Tree 12 := .split 18 0xb4838043b5938493958395437543b3979764936491647463654391436143604340317430 3 6 (75435969361442) box11104_15_gram68 box11104_15_gram71
private theorem box11104_15_gram67_checked : box11104_15_gram67.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram66_left = true :=
  Tree.checkToFrom_split_eq box11104_15_gram67_run box11104_15_gram67_left_eq box11104_15_gram67_right_eq box11104_15_gram68_checked box11104_15_gram71_checked

private def box11104_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram66_right.bind (run row11104Orientation.signs 32 0x75b8b573879075b88043879084908043b48375637521b3979764b59384939583b2737463726351639543904375626532324021407430b397936470636543604390414031))).map Grid.toRows)
private def box11104_15_gram74_run0 : Option (Grid 12) := box11104_15_gram74_run0Rows.map Grid.ofRows
private theorem box11104_15_gram74_run0_eq : (box11104_15_gram66_right.bind (run row11104Orientation.signs 32 0x75b8b573879075b88043879084908043b48375637521b3979764b59384939583b2737463726351639543904375626532324021407430b397936470636543604390414031)) = box11104_15_gram74_run0 := by decide +kernel

private def box11104_15_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram74_run0.bind (run row11104Orientation.signs 2 0x75b8b573))).map Grid.toRows)
private def box11104_15_gram74_run32 : Option (Grid 12) := box11104_15_gram74_run32Rows.map Grid.ofRows
private theorem box11104_15_gram74_run32_eq : (box11104_15_gram74_run0.bind (run row11104Orientation.signs 2 0x75b8b573)) = box11104_15_gram74_run32 := by decide +kernel

private theorem box11104_15_gram74_run : box11104_15_gram66_right.bind (run row11104Orientation.signs 34 0x75b8b573879075b88043879084908043b48375637521b3979764b59384939583b2737463726351639543904375626532324021407430b397936470636543604390414031) = box11104_15_gram74_run32 :=
  run_from_eq row11104Orientation.signs 32 2 0x75b8b573879075b88043879084908043b48375637521b3979764b59384939583b2737463726351639543904375626532324021407430b397936470636543604390414031 box11104_15_gram74_run0_eq (box11104_15_gram74_run32_eq)

private def box11104_15_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram74_run32 0 0 3 6 (75435969361442) false).map Grid.toRows)
private def box11104_15_gram74_left : Option (Grid 12) := box11104_15_gram74_leftRows.map Grid.ofRows
private theorem box11104_15_gram74_left_eq : splitChild? row11104Orientation.signs box11104_15_gram74_run32 0 0 3 6 (75435969361442) false = box11104_15_gram74_left := by decide +kernel

private def box11104_15_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram74_run32 0 0 3 6 (75435969361442) true).map Grid.toRows)
private def box11104_15_gram74_right : Option (Grid 12) := box11104_15_gram74_rightRows.map Grid.ofRows
private theorem box11104_15_gram74_right_eq : splitChild? row11104Orientation.signs box11104_15_gram74_run32 0 0 3 6 (75435969361442) true = box11104_15_gram74_right := by decide +kernel

private def box11104_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram74_left.bind (run row11104Orientation.signs 14 0x327575a4546372636532324054baa7b9b4979764b573756374634263))).map Grid.toRows)
private def box11104_15_gram75_run0 : Option (Grid 12) := box11104_15_gram75_run0Rows.map Grid.ofRows
private theorem box11104_15_gram75_run0_eq : (box11104_15_gram74_left.bind (run row11104Orientation.signs 14 0x327575a4546372636532324054baa7b9b4979764b573756374634263)) = box11104_15_gram75_run0 := by decide +kernel

private theorem box11104_15_gram75_run : box11104_15_gram74_left.bind (run row11104Orientation.signs 14 0x327575a4546372636532324054baa7b9b4979764b573756374634263) = box11104_15_gram75_run0 :=
  box11104_15_gram75_run0_eq

def box11104_15_gram75 : Tree 12 := .close 14 0x327575a4546372636532324054baa7b9b4979764b573756374634263
private theorem box11104_15_gram75_checked : box11104_15_gram75.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram74_left = true :=
  Tree.checkToFrom_close_eq box11104_15_gram75_run (by decide +kernel)

private def box11104_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram74_right.bind (run row11104Orientation.signs 28 0x74b2b472b297b4a5b28582548493b573756354637263924382436532324054ba75b8b497b397b27497649364b57387637563746342638643))).map Grid.toRows)
private def box11104_15_gram76_run0 : Option (Grid 12) := box11104_15_gram76_run0Rows.map Grid.ofRows
private theorem box11104_15_gram76_run0_eq : (box11104_15_gram74_right.bind (run row11104Orientation.signs 28 0x74b2b472b297b4a5b28582548493b573756354637263924382436532324054ba75b8b497b397b27497649364b57387637563746342638643)) = box11104_15_gram76_run0 := by decide +kernel

private theorem box11104_15_gram76_run : box11104_15_gram74_right.bind (run row11104Orientation.signs 28 0x74b2b472b297b4a5b28582548493b573756354637263924382436532324054ba75b8b497b397b27497649364b57387637563746342638643) = box11104_15_gram76_run0 :=
  box11104_15_gram76_run0_eq

def box11104_15_gram76 : Tree 12 := .close 28 0x74b2b472b297b4a5b28582548493b573756354637263924382436532324054ba75b8b497b397b27497649364b57387637563746342638643
private theorem box11104_15_gram76_checked : box11104_15_gram76.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram74_right = true :=
  Tree.checkToFrom_close_eq box11104_15_gram76_run (by decide +kernel)

def box11104_15_gram74 : Tree 12 := .split 34 0x75b8b573879075b88043879084908043b48375637521b3979764b59384939583b2737463726351639543904375626532324021407430b397936470636543604390414031 3 6 (75435969361442) box11104_15_gram75 box11104_15_gram76
private theorem box11104_15_gram74_checked : box11104_15_gram74.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram66_right = true :=
  Tree.checkToFrom_split_eq box11104_15_gram74_run box11104_15_gram74_left_eq box11104_15_gram74_right_eq box11104_15_gram75_checked box11104_15_gram76_checked

def box11104_15_gram66 : Tree 12 := .split 4 0x8763706360436031 3 4 (39396067590814) box11104_15_gram67 box11104_15_gram74
private theorem box11104_15_gram66_checked : box11104_15_gram66.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram65_left = true :=
  Tree.checkToFrom_split_eq box11104_15_gram66_run box11104_15_gram66_left_eq box11104_15_gram66_right_eq box11104_15_gram67_checked box11104_15_gram74_checked

private def box11104_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram65_right.bind (run row11104Orientation.signs 3 0x876354637163))).map Grid.toRows)
private def box11104_15_gram77_run0 : Option (Grid 12) := box11104_15_gram77_run0Rows.map Grid.ofRows
private theorem box11104_15_gram77_run0_eq : (box11104_15_gram65_right.bind (run row11104Orientation.signs 3 0x876354637163)) = box11104_15_gram77_run0 := by decide +kernel

private theorem box11104_15_gram77_run : box11104_15_gram65_right.bind (run row11104Orientation.signs 3 0x876354637163) = box11104_15_gram77_run0 :=
  box11104_15_gram77_run0_eq

private def box11104_15_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram77_run0 0 0 3 4 (39396067590814) false).map Grid.toRows)
private def box11104_15_gram77_left : Option (Grid 12) := box11104_15_gram77_leftRows.map Grid.ofRows
private theorem box11104_15_gram77_left_eq : splitChild? row11104Orientation.signs box11104_15_gram77_run0 0 0 3 4 (39396067590814) false = box11104_15_gram77_left := by decide +kernel

private def box11104_15_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram77_run0 0 0 3 4 (39396067590814) true).map Grid.toRows)
private def box11104_15_gram77_right : Option (Grid 12) := box11104_15_gram77_rightRows.map Grid.ofRows
private theorem box11104_15_gram77_right_eq : splitChild? row11104Orientation.signs box11104_15_gram77_run0 0 0 3 4 (39396067590814) true = box11104_15_gram77_right := by decide +kernel

private def box11104_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram77_left.bind (run row11104Orientation.signs 9 0xb59384939543754393647463654374314031))).map Grid.toRows)
private def box11104_15_gram78_run0 : Option (Grid 12) := box11104_15_gram78_run0Rows.map Grid.ofRows
private theorem box11104_15_gram78_run0_eq : (box11104_15_gram77_left.bind (run row11104Orientation.signs 9 0xb59384939543754393647463654374314031)) = box11104_15_gram78_run0 := by decide +kernel

private theorem box11104_15_gram78_run : box11104_15_gram77_left.bind (run row11104Orientation.signs 9 0xb59384939543754393647463654374314031) = box11104_15_gram78_run0 :=
  box11104_15_gram78_run0_eq

private def box11104_15_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram78_run0 0 0 3 6 (85560324340962) false).map Grid.toRows)
private def box11104_15_gram78_left : Option (Grid 12) := box11104_15_gram78_leftRows.map Grid.ofRows
private theorem box11104_15_gram78_left_eq : splitChild? row11104Orientation.signs box11104_15_gram78_run0 0 0 3 6 (85560324340962) false = box11104_15_gram78_left := by decide +kernel

private def box11104_15_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram78_run0 0 0 3 6 (85560324340962) true).map Grid.toRows)
private def box11104_15_gram78_right : Option (Grid 12) := box11104_15_gram78_rightRows.map Grid.ofRows
private theorem box11104_15_gram78_right_eq : splitChild? row11104Orientation.signs box11104_15_gram78_run0 0 0 3 6 (85560324340962) true = box11104_15_gram78_right := by decide +kernel

private def box11104_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram78_left.bind (run row11104Orientation.signs 32 0x54bab597954354ba75b8b57375b887638790864380439031b4978493b483b573756370637543914390436031326075baa7b9b397976493647463614360436031))).map Grid.toRows)
private def box11104_15_gram79_run0 : Option (Grid 12) := box11104_15_gram79_run0Rows.map Grid.ofRows
private theorem box11104_15_gram79_run0_eq : (box11104_15_gram78_left.bind (run row11104Orientation.signs 32 0x54bab597954354ba75b8b57375b887638790864380439031b4978493b483b573756370637543914390436031326075baa7b9b397976493647463614360436031)) = box11104_15_gram79_run0 := by decide +kernel

private theorem box11104_15_gram79_run : box11104_15_gram78_left.bind (run row11104Orientation.signs 32 0x54bab597954354ba75b8b57375b887638790864380439031b4978493b483b573756370637543914390436031326075baa7b9b397976493647463614360436031) = box11104_15_gram79_run0 :=
  box11104_15_gram79_run0_eq

private def box11104_15_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram79_run0 0 0 3 4 (34636219772208) false).map Grid.toRows)
private def box11104_15_gram79_left : Option (Grid 12) := box11104_15_gram79_leftRows.map Grid.ofRows
private theorem box11104_15_gram79_left_eq : splitChild? row11104Orientation.signs box11104_15_gram79_run0 0 0 3 4 (34636219772208) false = box11104_15_gram79_left := by decide +kernel

private def box11104_15_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram79_run0 0 0 3 4 (34636219772208) true).map Grid.toRows)
private def box11104_15_gram79_right : Option (Grid 12) := box11104_15_gram79_rightRows.map Grid.ofRows
private theorem box11104_15_gram79_right_eq : splitChild? row11104Orientation.signs box11104_15_gram79_run0 0 0 3 4 (34636219772208) true = box11104_15_gram79_right := by decide +kernel

private def box11104_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram79_left.bind (run row11104Orientation.signs 32 0xb1a4a154b483a1b2b172b36272b1b671b2717251b6215170213054bab476b376b685b285b1a4a25482543254a154b483b5736573756372634263824351435062b3426532b271217054ba75b8b28582543254b483b573657387637563726342635163864382436532b671326054ba75b853b8b597b197a197879384938763756342637063864395439143653260313260324054baa7b975b853b8b597b497b397976493648493b18387637563746371638643954365438143614360434031))).map Grid.toRows)
private def box11104_15_gram80_run0 : Option (Grid 12) := box11104_15_gram80_run0Rows.map Grid.ofRows
private theorem box11104_15_gram80_run0_eq : (box11104_15_gram79_left.bind (run row11104Orientation.signs 32 0xb1a4a154b483a1b2b172b36272b1b671b2717251b6215170213054bab476b376b685b285b1a4a25482543254a154b483b5736573756372634263824351435062b3426532b271217054ba75b8b28582543254b483b573657387637563726342635163864382436532b671326054ba75b853b8b597b197a197879384938763756342637063864395439143653260313260324054baa7b975b853b8b597b497b397976493648493b18387637563746371638643954365438143614360434031)) = box11104_15_gram80_run0 := by decide +kernel

private def box11104_15_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram80_run0.bind (run row11104Orientation.signs 32 0xb1a4a154b483a1b2b172b36272b1b671b2717251b6215170213054bab476b376b685b285b1a4a25482543254a154b483b5736573756372634263824351435062b3426532b271217054ba75b8b28582543254b483b573657387637563726342635163864382436532b671326054ba75b853b8b597b197a197879384938763))).map Grid.toRows)
private def box11104_15_gram80_run32 : Option (Grid 12) := box11104_15_gram80_run32Rows.map Grid.ofRows
private theorem box11104_15_gram80_run32_eq : (box11104_15_gram80_run0.bind (run row11104Orientation.signs 32 0xb1a4a154b483a1b2b172b36272b1b671b2717251b6215170213054bab476b376b685b285b1a4a25482543254a154b483b5736573756372634263824351435062b3426532b271217054ba75b8b28582543254b483b573657387637563726342635163864382436532b671326054ba75b853b8b597b197a197879384938763)) = box11104_15_gram80_run32 := by decide +kernel

private def box11104_15_gram80_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram80_run32.bind (run row11104Orientation.signs 31 0xb1a4a154b483a1b2b172b36272b1b671b2717251b6215170213054bab476b376b685b285b1a4a25482543254a154b483b573657375637263426382435143))).map Grid.toRows)
private def box11104_15_gram80_run64 : Option (Grid 12) := box11104_15_gram80_run64Rows.map Grid.ofRows
private theorem box11104_15_gram80_run64_eq : (box11104_15_gram80_run32.bind (run row11104Orientation.signs 31 0xb1a4a154b483a1b2b172b36272b1b671b2717251b6215170213054bab476b376b685b285b1a4a25482543254a154b483b573657375637263426382435143)) = box11104_15_gram80_run64 := by decide +kernel

private theorem box11104_15_gram80_run : box11104_15_gram79_left.bind (run row11104Orientation.signs 95 0xb1a4a154b483a1b2b172b36272b1b671b2717251b6215170213054bab476b376b685b285b1a4a25482543254a154b483b5736573756372634263824351435062b3426532b271217054ba75b8b28582543254b483b573657387637563726342635163864382436532b671326054ba75b853b8b597b197a197879384938763756342637063864395439143653260313260324054baa7b975b853b8b597b497b397976493648493b18387637563746371638643954365438143614360434031) = box11104_15_gram80_run64 :=
  run_from_eq row11104Orientation.signs 32 63 0xb1a4a154b483a1b2b172b36272b1b671b2717251b6215170213054bab476b376b685b285b1a4a25482543254a154b483b5736573756372634263824351435062b3426532b271217054ba75b8b28582543254b483b573657387637563726342635163864382436532b671326054ba75b853b8b597b197a197879384938763756342637063864395439143653260313260324054baa7b975b853b8b597b497b397976493648493b18387637563746371638643954365438143614360434031 box11104_15_gram80_run0_eq (run_from_eq row11104Orientation.signs 32 31 0xb1a4a154b483a1b2b172b36272b1b671b2717251b6215170213054bab476b376b685b285b1a4a25482543254a154b483b5736573756372634263824351435062b3426532b271217054ba75b8b28582543254b483b573657387637563726342635163864382436532b671326054ba75b853b8b597b197a197879384938763 box11104_15_gram80_run32_eq (box11104_15_gram80_run64_eq))

def box11104_15_gram80 : Tree 12 := .close 95 0xb1a4a154b483a1b2b172b36272b1b671b2717251b6215170213054bab476b376b685b285b1a4a25482543254a154b483b5736573756372634263824351435062b3426532b271217054ba75b8b28582543254b483b573657387637563726342635163864382436532b671326054ba75b853b8b597b197a197879384938763756342637063864395439143653260313260324054baa7b975b853b8b597b497b397976493648493b18387637563746371638643954365438143614360434031
private theorem box11104_15_gram80_checked : box11104_15_gram80.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram79_left = true :=
  Tree.checkToFrom_close_eq box11104_15_gram80_run (by decide +kernel)

private def box11104_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram79_right.bind (run row11104Orientation.signs 32 0x74b2b4727251214042b7b476b685b285b27482548493b483b573657375637263426351638643824351436532324054ba75b8b597b497b397b28597649364849387637563746342637163864395436543824361434031))).map Grid.toRows)
private def box11104_15_gram81_run0 : Option (Grid 12) := box11104_15_gram81_run0Rows.map Grid.ofRows
private theorem box11104_15_gram81_run0_eq : (box11104_15_gram79_right.bind (run row11104Orientation.signs 32 0x74b2b4727251214042b7b476b685b285b27482548493b483b573657375637263426351638643824351436532324054ba75b8b597b497b397b28597649364849387637563746342637163864395436543824361434031)) = box11104_15_gram81_run0 := by decide +kernel

private def box11104_15_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram81_run0.bind (run row11104Orientation.signs 11 0x74b2b4727251214042b7b476b685b285b27482548493))).map Grid.toRows)
private def box11104_15_gram81_run32 : Option (Grid 12) := box11104_15_gram81_run32Rows.map Grid.ofRows
private theorem box11104_15_gram81_run32_eq : (box11104_15_gram81_run0.bind (run row11104Orientation.signs 11 0x74b2b4727251214042b7b476b685b285b27482548493)) = box11104_15_gram81_run32 := by decide +kernel

private theorem box11104_15_gram81_run : box11104_15_gram79_right.bind (run row11104Orientation.signs 43 0x74b2b4727251214042b7b476b685b285b27482548493b483b573657375637263426351638643824351436532324054ba75b8b597b497b397b28597649364849387637563746342637163864395436543824361434031) = box11104_15_gram81_run32 :=
  run_from_eq row11104Orientation.signs 32 11 0x74b2b4727251214042b7b476b685b285b27482548493b483b573657375637263426351638643824351436532324054ba75b8b597b497b397b28597649364849387637563746342637163864395436543824361434031 box11104_15_gram81_run0_eq (box11104_15_gram81_run32_eq)

def box11104_15_gram81 : Tree 12 := .close 43 0x74b2b4727251214042b7b476b685b285b27482548493b483b573657375637263426351638643824351436532324054ba75b8b597b497b397b28597649364849387637563746342637163864395436543824361434031
private theorem box11104_15_gram81_checked : box11104_15_gram81.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram79_right = true :=
  Tree.checkToFrom_close_eq box11104_15_gram81_run (by decide +kernel)

def box11104_15_gram79 : Tree 12 := .split 32 0x54bab597954354ba75b8b57375b887638790864380439031b4978493b483b573756370637543914390436031326075baa7b9b397976493647463614360436031 3 4 (34636219772208) box11104_15_gram80 box11104_15_gram81
private theorem box11104_15_gram79_checked : box11104_15_gram79.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram78_left = true :=
  Tree.checkToFrom_split_eq box11104_15_gram79_run box11104_15_gram79_left_eq box11104_15_gram79_right_eq box11104_15_gram80_checked box11104_15_gram81_checked

private def box11104_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram78_right.bind (run row11104Orientation.signs 17 0x75b8879080439031b59384937063954391439043a7b9b39797649364876374636043))).map Grid.toRows)
private def box11104_15_gram82_run0 : Option (Grid 12) := box11104_15_gram82_run0Rows.map Grid.ofRows
private theorem box11104_15_gram82_run0_eq : (box11104_15_gram78_right.bind (run row11104Orientation.signs 17 0x75b8879080439031b59384937063954391439043a7b9b39797649364876374636043)) = box11104_15_gram82_run0 := by decide +kernel

private theorem box11104_15_gram82_run : box11104_15_gram78_right.bind (run row11104Orientation.signs 17 0x75b8879080439031b59384937063954391439043a7b9b39797649364876374636043) = box11104_15_gram82_run0 :=
  box11104_15_gram82_run0_eq

private def box11104_15_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram82_run0 0 0 3 4 (34636219772208) false).map Grid.toRows)
private def box11104_15_gram82_left : Option (Grid 12) := box11104_15_gram82_leftRows.map Grid.ofRows
private theorem box11104_15_gram82_left_eq : splitChild? row11104Orientation.signs box11104_15_gram82_run0 0 0 3 4 (34636219772208) false = box11104_15_gram82_left := by decide +kernel

private def box11104_15_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram82_run0 0 0 3 4 (34636219772208) true).map Grid.toRows)
private def box11104_15_gram82_right : Option (Grid 12) := box11104_15_gram82_rightRows.map Grid.ofRows
private theorem box11104_15_gram82_right_eq : splitChild? row11104Orientation.signs box11104_15_gram82_run0 0 0 3 4 (34636219772208) true = box11104_15_gram82_right := by decide +kernel

private def box11104_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram82_left.bind (run row11104Orientation.signs 32 0x21b7b1a6b685b2858265a154657375637263a643824353626532b671b57165717251a341517021703260534054ba53b8b1a642763276a15451637063504350626052b5717251517054ba53b8657375635163a64350435062b571a341217054ba75b853b8a15465738763726386435143b671b571326054ba75b8a397b197a19787938493706391435143b57172616031324054baa7b9a3b975b8b497b397b197a376a67497649364b483b183b5737563746371635163654391438143614360434031))).map Grid.toRows)
private def box11104_15_gram83_run0 : Option (Grid 12) := box11104_15_gram83_run0Rows.map Grid.ofRows
private theorem box11104_15_gram83_run0_eq : (box11104_15_gram82_left.bind (run row11104Orientation.signs 32 0x21b7b1a6b685b2858265a154657375637263a643824353626532b671b57165717251a341517021703260534054ba53b8b1a642763276a15451637063504350626052b5717251517054ba53b8657375635163a64350435062b571a341217054ba75b853b8a15465738763726386435143b671b571326054ba75b8a397b197a19787938493706391435143b57172616031324054baa7b9a3b975b8b497b397b197a376a67497649364b483b183b5737563746371635163654391438143614360434031)) = box11104_15_gram83_run0 := by decide +kernel

private def box11104_15_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram83_run0.bind (run row11104Orientation.signs 32 0x21b7b1a6b685b2858265a154657375637263a643824353626532b671b57165717251a341517021703260534054ba53b8b1a642763276a15451637063504350626052b5717251517054ba53b8657375635163a64350435062b571a341217054ba75b853b8a15465738763726386435143b671b571326054ba75b8a397b197a1978793))).map Grid.toRows)
private def box11104_15_gram83_run32 : Option (Grid 12) := box11104_15_gram83_run32Rows.map Grid.ofRows
private theorem box11104_15_gram83_run32_eq : (box11104_15_gram83_run0.bind (run row11104Orientation.signs 32 0x21b7b1a6b685b2858265a154657375637263a643824353626532b671b57165717251a341517021703260534054ba53b8b1a642763276a15451637063504350626052b5717251517054ba53b8657375635163a64350435062b571a341217054ba75b853b8a15465738763726386435143b671b571326054ba75b8a397b197a1978793)) = box11104_15_gram83_run32 := by decide +kernel

private def box11104_15_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram83_run32.bind (run row11104Orientation.signs 32 0x21b7b1a6b685b2858265a154657375637263a643824353626532b671b57165717251a341517021703260534054ba53b8b1a642763276a15451637063504350626052))).map Grid.toRows)
private def box11104_15_gram83_run64 : Option (Grid 12) := box11104_15_gram83_run64Rows.map Grid.ofRows
private theorem box11104_15_gram83_run64_eq : (box11104_15_gram83_run32.bind (run row11104Orientation.signs 32 0x21b7b1a6b685b2858265a154657375637263a643824353626532b671b57165717251a341517021703260534054ba53b8b1a642763276a15451637063504350626052)) = box11104_15_gram83_run64 := by decide +kernel

private def box11104_15_gram83_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram83_run64.bind (run row11104Orientation.signs 1 0x21b7))).map Grid.toRows)
private def box11104_15_gram83_run96 : Option (Grid 12) := box11104_15_gram83_run96Rows.map Grid.ofRows
private theorem box11104_15_gram83_run96_eq : (box11104_15_gram83_run64.bind (run row11104Orientation.signs 1 0x21b7)) = box11104_15_gram83_run96 := by decide +kernel

private theorem box11104_15_gram83_run : box11104_15_gram82_left.bind (run row11104Orientation.signs 97 0x21b7b1a6b685b2858265a154657375637263a643824353626532b671b57165717251a341517021703260534054ba53b8b1a642763276a15451637063504350626052b5717251517054ba53b8657375635163a64350435062b571a341217054ba75b853b8a15465738763726386435143b671b571326054ba75b8a397b197a19787938493706391435143b57172616031324054baa7b9a3b975b8b497b397b197a376a67497649364b483b183b5737563746371635163654391438143614360434031) = box11104_15_gram83_run96 :=
  run_from_eq row11104Orientation.signs 32 65 0x21b7b1a6b685b2858265a154657375637263a643824353626532b671b57165717251a341517021703260534054ba53b8b1a642763276a15451637063504350626052b5717251517054ba53b8657375635163a64350435062b571a341217054ba75b853b8a15465738763726386435143b671b571326054ba75b8a397b197a19787938493706391435143b57172616031324054baa7b9a3b975b8b497b397b197a376a67497649364b483b183b5737563746371635163654391438143614360434031 box11104_15_gram83_run0_eq (run_from_eq row11104Orientation.signs 32 33 0x21b7b1a6b685b2858265a154657375637263a643824353626532b671b57165717251a341517021703260534054ba53b8b1a642763276a15451637063504350626052b5717251517054ba53b8657375635163a64350435062b571a341217054ba75b853b8a15465738763726386435143b671b571326054ba75b8a397b197a1978793 box11104_15_gram83_run32_eq (run_from_eq row11104Orientation.signs 32 1 0x21b7b1a6b685b2858265a154657375637263a643824353626532b671b57165717251a341517021703260534054ba53b8b1a642763276a15451637063504350626052 box11104_15_gram83_run64_eq (box11104_15_gram83_run96_eq)))

def box11104_15_gram83 : Tree 12 := .close 97 0x21b7b1a6b685b2858265a154657375637263a643824353626532b671b57165717251a341517021703260534054ba53b8b1a642763276a15451637063504350626052b5717251517054ba53b8657375635163a64350435062b571a341217054ba75b853b8a15465738763726386435143b671b571326054ba75b8a397b197a19787938493706391435143b57172616031324054baa7b9a3b975b8b497b397b197a376a67497649364b483b183b5737563746371635163654391438143614360434031
private theorem box11104_15_gram83_checked : box11104_15_gram83.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram82_left = true :=
  Tree.checkToFrom_close_eq box11104_15_gram83_run (by decide +kernel)

private def box11104_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram82_right.bind (run row11104Orientation.signs 31 0x6342324042b732b7b386b685b2858265b483b57365737563726342638643824365327261324075b8b39793648493b5738763756374638643654361434031))).map Grid.toRows)
private def box11104_15_gram84_run0 : Option (Grid 12) := box11104_15_gram84_run0Rows.map Grid.ofRows
private theorem box11104_15_gram84_run0_eq : (box11104_15_gram82_right.bind (run row11104Orientation.signs 31 0x6342324042b732b7b386b685b2858265b483b57365737563726342638643824365327261324075b8b39793648493b5738763756374638643654361434031)) = box11104_15_gram84_run0 := by decide +kernel

private theorem box11104_15_gram84_run : box11104_15_gram82_right.bind (run row11104Orientation.signs 31 0x6342324042b732b7b386b685b2858265b483b57365737563726342638643824365327261324075b8b39793648493b5738763756374638643654361434031) = box11104_15_gram84_run0 :=
  box11104_15_gram84_run0_eq

def box11104_15_gram84 : Tree 12 := .close 31 0x6342324042b732b7b386b685b2858265b483b57365737563726342638643824365327261324075b8b39793648493b5738763756374638643654361434031
private theorem box11104_15_gram84_checked : box11104_15_gram84.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram82_right = true :=
  Tree.checkToFrom_close_eq box11104_15_gram84_run (by decide +kernel)

def box11104_15_gram82 : Tree 12 := .split 17 0x75b8879080439031b59384937063954391439043a7b9b39797649364876374636043 3 4 (34636219772208) box11104_15_gram83 box11104_15_gram84
private theorem box11104_15_gram82_checked : box11104_15_gram82.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram78_right = true :=
  Tree.checkToFrom_split_eq box11104_15_gram82_run box11104_15_gram82_left_eq box11104_15_gram82_right_eq box11104_15_gram83_checked box11104_15_gram84_checked

def box11104_15_gram78 : Tree 12 := .split 9 0xb59384939543754393647463654374314031 3 6 (85560324340962) box11104_15_gram79 box11104_15_gram82
private theorem box11104_15_gram78_checked : box11104_15_gram78.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram77_left = true :=
  Tree.checkToFrom_split_eq box11104_15_gram78_run box11104_15_gram78_left_eq box11104_15_gram78_right_eq box11104_15_gram79_checked box11104_15_gram82_checked

private def box11104_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram77_right.bind (run row11104Orientation.signs 31 0x75b887908043b397b2749764b5938493b483b273746372634263954390437561324074307520936472637163516370636543614360435043904140313240))).map Grid.toRows)
private def box11104_15_gram85_run0 : Option (Grid 12) := box11104_15_gram85_run0Rows.map Grid.ofRows
private theorem box11104_15_gram85_run0_eq : (box11104_15_gram77_right.bind (run row11104Orientation.signs 31 0x75b887908043b397b2749764b5938493b483b273746372634263954390437561324074307520936472637163516370636543614360435043904140313240)) = box11104_15_gram85_run0 := by decide +kernel

private theorem box11104_15_gram85_run : box11104_15_gram77_right.bind (run row11104Orientation.signs 31 0x75b887908043b397b2749764b5938493b483b273746372634263954390437561324074307520936472637163516370636543614360435043904140313240) = box11104_15_gram85_run0 :=
  box11104_15_gram85_run0_eq

private def box11104_15_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram85_run0 0 0 3 6 (85560324340962) false).map Grid.toRows)
private def box11104_15_gram85_left : Option (Grid 12) := box11104_15_gram85_leftRows.map Grid.ofRows
private theorem box11104_15_gram85_left_eq : splitChild? row11104Orientation.signs box11104_15_gram85_run0 0 0 3 6 (85560324340962) false = box11104_15_gram85_left := by decide +kernel

private def box11104_15_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram85_run0 0 0 3 6 (85560324340962) true).map Grid.toRows)
private def box11104_15_gram85_right : Option (Grid 12) := box11104_15_gram85_rightRows.map Grid.ofRows
private theorem box11104_15_gram85_right_eq : splitChild? row11104Orientation.signs box11104_15_gram85_run0 0 0 3 6 (85560324340962) true = box11104_15_gram85_right := by decide +kernel

private def box11104_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram85_left.bind (run row11104Orientation.signs 29 0x754374b2b47254bab4765376b685b2858265b573657375b8876386438243b2978493b48392437261b39797649364b57375637463726361436532))).map Grid.toRows)
private def box11104_15_gram86_run0 : Option (Grid 12) := box11104_15_gram86_run0Rows.map Grid.ofRows
private theorem box11104_15_gram86_run0_eq : (box11104_15_gram85_left.bind (run row11104Orientation.signs 29 0x754374b2b47254bab4765376b685b2858265b573657375b8876386438243b2978493b48392437261b39797649364b57375637463726361436532)) = box11104_15_gram86_run0 := by decide +kernel

private theorem box11104_15_gram86_run : box11104_15_gram85_left.bind (run row11104Orientation.signs 29 0x754374b2b47254bab4765376b685b2858265b573657375b8876386438243b2978493b48392437261b39797649364b57375637463726361436532) = box11104_15_gram86_run0 :=
  box11104_15_gram86_run0_eq

def box11104_15_gram86 : Tree 12 := .close 29 0x754374b2b47254bab4765376b685b2858265b573657375b8876386438243b2978493b48392437261b39797649364b57375637463726361436532
private theorem box11104_15_gram86_checked : box11104_15_gram86.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram85_left = true :=
  Tree.checkToFrom_close_eq box11104_15_gram86_run (by decide +kernel)

private def box11104_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram85_right.bind (run row11104Orientation.signs 17 0x635232b7b386b376b685b2858265b5736573824375b8b57387637563726386436532))).map Grid.toRows)
private def box11104_15_gram87_run0 : Option (Grid 12) := box11104_15_gram87_run0Rows.map Grid.ofRows
private theorem box11104_15_gram87_run0_eq : (box11104_15_gram85_right.bind (run row11104Orientation.signs 17 0x635232b7b386b376b685b2858265b5736573824375b8b57387637563726386436532)) = box11104_15_gram87_run0 := by decide +kernel

private theorem box11104_15_gram87_run : box11104_15_gram85_right.bind (run row11104Orientation.signs 17 0x635232b7b386b376b685b2858265b5736573824375b8b57387637563726386436532) = box11104_15_gram87_run0 :=
  box11104_15_gram87_run0_eq

def box11104_15_gram87 : Tree 12 := .close 17 0x635232b7b386b376b685b2858265b5736573824375b8b57387637563726386436532
private theorem box11104_15_gram87_checked : box11104_15_gram87.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram85_right = true :=
  Tree.checkToFrom_close_eq box11104_15_gram87_run (by decide +kernel)

def box11104_15_gram85 : Tree 12 := .split 31 0x75b887908043b397b2749764b5938493b483b273746372634263954390437561324074307520936472637163516370636543614360435043904140313240 3 6 (85560324340962) box11104_15_gram86 box11104_15_gram87
private theorem box11104_15_gram85_checked : box11104_15_gram85.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram77_right = true :=
  Tree.checkToFrom_split_eq box11104_15_gram85_run box11104_15_gram85_left_eq box11104_15_gram85_right_eq box11104_15_gram86_checked box11104_15_gram87_checked

def box11104_15_gram77 : Tree 12 := .split 3 0x876354637163 3 4 (39396067590814) box11104_15_gram78 box11104_15_gram85
private theorem box11104_15_gram77_checked : box11104_15_gram77.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram65_right = true :=
  Tree.checkToFrom_split_eq box11104_15_gram77_run box11104_15_gram77_left_eq box11104_15_gram77_right_eq box11104_15_gram78_checked box11104_15_gram85_checked

def box11104_15_gram65 : Tree 12 := .split 1 0x4031 3 6 (80498146851202) box11104_15_gram66 box11104_15_gram77
theorem box11104_15_gram65_checked : box11104_15_gram65.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram64_left = true :=
  Tree.checkToFrom_split_eq box11104_15_gram65_run box11104_15_gram65_left_eq box11104_15_gram65_right_eq box11104_15_gram66_checked box11104_15_gram77_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
