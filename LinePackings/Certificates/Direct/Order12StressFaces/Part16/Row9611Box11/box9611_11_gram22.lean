module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9611Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9611Box11.Bounds

/-! # Gram checks for row 9611 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box9611_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram0_right.bind (run row9611Orientation.signs 9 0x814343104031431040314310403143104031))).map Grid.toRows)
private def box9611_11_gram22_run0 : Option (Grid 12) := box9611_11_gram22_run0Rows.map Grid.ofRows
private theorem box9611_11_gram22_run0_eq : (box9611_11_gram0_right.bind (run row9611Orientation.signs 9 0x814343104031431040314310403143104031)) = box9611_11_gram22_run0 := by decide +kernel

private theorem box9611_11_gram22_run : box9611_11_gram0_right.bind (run row9611Orientation.signs 9 0x814343104031431040314310403143104031) = box9611_11_gram22_run0 :=
  box9611_11_gram22_run0_eq

private def box9611_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram22_run0 0 0 1 8 (154316695378488) false).map Grid.toRows)
private def box9611_11_gram22_left : Option (Grid 12) := box9611_11_gram22_leftRows.map Grid.ofRows
private theorem box9611_11_gram22_left_eq : splitChild? row9611Orientation.signs box9611_11_gram22_run0 0 0 1 8 (154316695378488) false = box9611_11_gram22_left := by decide +kernel

private def box9611_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram22_run0 0 0 1 8 (154316695378488) true).map Grid.toRows)
private def box9611_11_gram22_right : Option (Grid 12) := box9611_11_gram22_rightRows.map Grid.ofRows
private theorem box9611_11_gram22_right_eq : splitChild? row9611Orientation.signs box9611_11_gram22_run0 0 0 1 8 (154316695378488) true = box9611_11_gram22_right := by decide +kernel

private def box9611_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram22_left.bind (run row9611Orientation.signs 8 0x43104086608460328041403132404381))).map Grid.toRows)
private def box9611_11_gram23_run0 : Option (Grid 12) := box9611_11_gram23_run0Rows.map Grid.ofRows
private theorem box9611_11_gram23_run0_eq : (box9611_11_gram22_left.bind (run row9611Orientation.signs 8 0x43104086608460328041403132404381)) = box9611_11_gram23_run0 := by decide +kernel

private theorem box9611_11_gram23_run : box9611_11_gram22_left.bind (run row9611Orientation.signs 8 0x43104086608460328041403132404381) = box9611_11_gram23_run0 :=
  box9611_11_gram23_run0_eq

def box9611_11_gram23 : Tree 12 := .close 8 0x43104086608460328041403132404381
private theorem box9611_11_gram23_checked : box9611_11_gram23.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box9611_11_gram23_run (by decide +kernel)

private def box9611_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram22_right.bind (run row9611Orientation.signs 2 0x43616184))).map Grid.toRows)
private def box9611_11_gram24_run0 : Option (Grid 12) := box9611_11_gram24_run0Rows.map Grid.ofRows
private theorem box9611_11_gram24_run0_eq : (box9611_11_gram22_right.bind (run row9611Orientation.signs 2 0x43616184)) = box9611_11_gram24_run0 := by decide +kernel

private theorem box9611_11_gram24_run : box9611_11_gram22_right.bind (run row9611Orientation.signs 2 0x43616184) = box9611_11_gram24_run0 :=
  box9611_11_gram24_run0_eq

private def box9611_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram24_run0 0 0 1 9 (165712614131302) false).map Grid.toRows)
private def box9611_11_gram24_left : Option (Grid 12) := box9611_11_gram24_leftRows.map Grid.ofRows
private theorem box9611_11_gram24_left_eq : splitChild? row9611Orientation.signs box9611_11_gram24_run0 0 0 1 9 (165712614131302) false = box9611_11_gram24_left := by decide +kernel

private def box9611_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram24_run0 0 0 1 9 (165712614131302) true).map Grid.toRows)
private def box9611_11_gram24_right : Option (Grid 12) := box9611_11_gram24_rightRows.map Grid.ofRows
private theorem box9611_11_gram24_right_eq : splitChild? row9611Orientation.signs box9611_11_gram24_run0 0 0 1 9 (165712614131302) true = box9611_11_gram24_right := by decide +kernel

private def box9611_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram24_left.bind (run row9611Orientation.signs 2 0x40312140))).map Grid.toRows)
private def box9611_11_gram25_run0 : Option (Grid 12) := box9611_11_gram25_run0Rows.map Grid.ofRows
private theorem box9611_11_gram25_run0_eq : (box9611_11_gram24_left.bind (run row9611Orientation.signs 2 0x40312140)) = box9611_11_gram25_run0 := by decide +kernel

private theorem box9611_11_gram25_run : box9611_11_gram24_left.bind (run row9611Orientation.signs 2 0x40312140) = box9611_11_gram25_run0 :=
  box9611_11_gram25_run0_eq

private def box9611_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram25_run0 0 0 1 8 (182007776513963) false).map Grid.toRows)
private def box9611_11_gram25_left : Option (Grid 12) := box9611_11_gram25_leftRows.map Grid.ofRows
private theorem box9611_11_gram25_left_eq : splitChild? row9611Orientation.signs box9611_11_gram25_run0 0 0 1 8 (182007776513963) false = box9611_11_gram25_left := by decide +kernel

private def box9611_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram25_run0 0 0 1 8 (182007776513963) true).map Grid.toRows)
private def box9611_11_gram25_right : Option (Grid 12) := box9611_11_gram25_rightRows.map Grid.ofRows
private theorem box9611_11_gram25_right_eq : splitChild? row9611Orientation.signs box9611_11_gram25_run0 0 0 1 8 (182007776513963) true = box9611_11_gram25_right := by decide +kernel

private def box9611_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram25_left.bind (run row9611Orientation.signs 17 0x20616031632121602130321021636032603121306320321021636031324061844381))).map Grid.toRows)
private def box9611_11_gram26_run0 : Option (Grid 12) := box9611_11_gram26_run0Rows.map Grid.ofRows
private theorem box9611_11_gram26_run0_eq : (box9611_11_gram25_left.bind (run row9611Orientation.signs 17 0x20616031632121602130321021636032603121306320321021636031324061844381)) = box9611_11_gram26_run0 := by decide +kernel

private theorem box9611_11_gram26_run : box9611_11_gram25_left.bind (run row9611Orientation.signs 17 0x20616031632121602130321021636032603121306320321021636031324061844381) = box9611_11_gram26_run0 :=
  box9611_11_gram26_run0_eq

def box9611_11_gram26 : Tree 12 := .close 17 0x20616031632121602130321021636032603121306320321021636031324061844381
private theorem box9611_11_gram26_checked : box9611_11_gram26.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box9611_11_gram26_run (by decide +kernel)

private def box9611_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram25_right.bind (run row9611Orientation.signs 7 0x2130324050424031436161844381))).map Grid.toRows)
private def box9611_11_gram27_run0 : Option (Grid 12) := box9611_11_gram27_run0Rows.map Grid.ofRows
private theorem box9611_11_gram27_run0_eq : (box9611_11_gram25_right.bind (run row9611Orientation.signs 7 0x2130324050424031436161844381)) = box9611_11_gram27_run0 := by decide +kernel

private theorem box9611_11_gram27_run : box9611_11_gram25_right.bind (run row9611Orientation.signs 7 0x2130324050424031436161844381) = box9611_11_gram27_run0 :=
  box9611_11_gram27_run0_eq

private def box9611_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram27_run0 0 0 1 9 (143719492372233) false).map Grid.toRows)
private def box9611_11_gram27_left : Option (Grid 12) := box9611_11_gram27_leftRows.map Grid.ofRows
private theorem box9611_11_gram27_left_eq : splitChild? row9611Orientation.signs box9611_11_gram27_run0 0 0 1 9 (143719492372233) false = box9611_11_gram27_left := by decide +kernel

private def box9611_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram27_run0 0 0 1 9 (143719492372233) true).map Grid.toRows)
private def box9611_11_gram27_right : Option (Grid 12) := box9611_11_gram27_rightRows.map Grid.ofRows
private theorem box9611_11_gram27_right_eq : splitChild? row9611Orientation.signs box9611_11_gram27_run0 0 0 1 9 (143719492372233) true = box9611_11_gram27_right := by decide +kernel

private def box9611_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram27_left.bind (run row9611Orientation.signs 4 0xb194b49696419041))).map Grid.toRows)
private def box9611_11_gram28_run0 : Option (Grid 12) := box9611_11_gram28_run0Rows.map Grid.ofRows
private theorem box9611_11_gram28_run0_eq : (box9611_11_gram27_left.bind (run row9611Orientation.signs 4 0xb194b49696419041)) = box9611_11_gram28_run0 := by decide +kernel

private theorem box9611_11_gram28_run : box9611_11_gram27_left.bind (run row9611Orientation.signs 4 0xb194b49696419041) = box9611_11_gram28_run0 :=
  box9611_11_gram28_run0_eq

private def box9611_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram28_run0 0 0 1 8 (195853317081701) false).map Grid.toRows)
private def box9611_11_gram28_left : Option (Grid 12) := box9611_11_gram28_leftRows.map Grid.ofRows
private theorem box9611_11_gram28_left_eq : splitChild? row9611Orientation.signs box9611_11_gram28_run0 0 0 1 8 (195853317081701) false = box9611_11_gram28_left := by decide +kernel

private def box9611_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram28_run0 0 0 1 8 (195853317081701) true).map Grid.toRows)
private def box9611_11_gram28_right : Option (Grid 12) := box9611_11_gram28_rightRows.map Grid.ofRows
private theorem box9611_11_gram28_right_eq : splitChild? row9611Orientation.signs box9611_11_gram28_run0 0 0 1 8 (195853317081701) true = box9611_11_gram28_right := by decide +kernel

private def box9611_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram28_left.bind (run row9611Orientation.signs 32 0x93b7b397b37697a5b3647583534276b1976193614361426132616321216095402130321087b975a9426371632163506260329761326160314031632165809540213032102163504276b1638143619641763160314031324021303210b19861842163638143819081408198418031))).map Grid.toRows)
private def box9611_11_gram29_run0 : Option (Grid 12) := box9611_11_gram29_run0Rows.map Grid.ofRows
private theorem box9611_11_gram29_run0_eq : (box9611_11_gram28_left.bind (run row9611Orientation.signs 32 0x93b7b397b37697a5b3647583534276b1976193614361426132616321216095402130321087b975a9426371632163506260329761326160314031632165809540213032102163504276b1638143619641763160314031324021303210b19861842163638143819081408198418031)) = box9611_11_gram29_run0 := by decide +kernel

private def box9611_11_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram29_run0.bind (run row9611Orientation.signs 23 0x93b7b397b37697a5b3647583534276b1976193614361426132616321216095402130321087b975a9426371632163))).map Grid.toRows)
private def box9611_11_gram29_run32 : Option (Grid 12) := box9611_11_gram29_run32Rows.map Grid.ofRows
private theorem box9611_11_gram29_run32_eq : (box9611_11_gram29_run0.bind (run row9611Orientation.signs 23 0x93b7b397b37697a5b3647583534276b1976193614361426132616321216095402130321087b975a9426371632163)) = box9611_11_gram29_run32 := by decide +kernel

private theorem box9611_11_gram29_run : box9611_11_gram28_left.bind (run row9611Orientation.signs 55 0x93b7b397b37697a5b3647583534276b1976193614361426132616321216095402130321087b975a9426371632163506260329761326160314031632165809540213032102163504276b1638143619641763160314031324021303210b19861842163638143819081408198418031) = box9611_11_gram29_run32 :=
  run_from_eq row9611Orientation.signs 32 23 0x93b7b397b37697a5b3647583534276b1976193614361426132616321216095402130321087b975a9426371632163506260329761326160314031632165809540213032102163504276b1638143619641763160314031324021303210b19861842163638143819081408198418031 box9611_11_gram29_run0_eq (box9611_11_gram29_run32_eq)

def box9611_11_gram29 : Tree 12 := .close 55 0x93b7b397b37697a5b3647583534276b1976193614361426132616321216095402130321087b975a9426371632163506260329761326160314031632165809540213032102163504276b1638143619641763160314031324021303210b19861842163638143819081408198418031
private theorem box9611_11_gram29_checked : box9611_11_gram29.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box9611_11_gram29_run (by decide +kernel)

private def box9611_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram28_right.bind (run row9611Orientation.signs 32 0x93b7b397b37697a576b19761754074b975a9b39893b795a7b3767183708397619540754087b974b975a9b39871837083506297616580954087b96084504276b1976193614031b196638476b1876143619641763196b8b19861844381908198418031))).map Grid.toRows)
private def box9611_11_gram30_run0 : Option (Grid 12) := box9611_11_gram30_run0Rows.map Grid.ofRows
private theorem box9611_11_gram30_run0_eq : (box9611_11_gram28_right.bind (run row9611Orientation.signs 32 0x93b7b397b37697a576b19761754074b975a9b39893b795a7b3767183708397619540754087b974b975a9b39871837083506297616580954087b96084504276b1976193614031b196638476b1876143619641763196b8b19861844381908198418031)) = box9611_11_gram30_run0 := by decide +kernel

private def box9611_11_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram30_run0.bind (run row9611Orientation.signs 17 0x93b7b397b37697a576b19761754074b975a9b39893b795a7b3767183708397619540))).map Grid.toRows)
private def box9611_11_gram30_run32 : Option (Grid 12) := box9611_11_gram30_run32Rows.map Grid.ofRows
private theorem box9611_11_gram30_run32_eq : (box9611_11_gram30_run0.bind (run row9611Orientation.signs 17 0x93b7b397b37697a576b19761754074b975a9b39893b795a7b3767183708397619540)) = box9611_11_gram30_run32 := by decide +kernel

private theorem box9611_11_gram30_run : box9611_11_gram28_right.bind (run row9611Orientation.signs 49 0x93b7b397b37697a576b19761754074b975a9b39893b795a7b3767183708397619540754087b974b975a9b39871837083506297616580954087b96084504276b1976193614031b196638476b1876143619641763196b8b19861844381908198418031) = box9611_11_gram30_run32 :=
  run_from_eq row9611Orientation.signs 32 17 0x93b7b397b37697a576b19761754074b975a9b39893b795a7b3767183708397619540754087b974b975a9b39871837083506297616580954087b96084504276b1976193614031b196638476b1876143619641763196b8b19861844381908198418031 box9611_11_gram30_run0_eq (box9611_11_gram30_run32_eq)

def box9611_11_gram30 : Tree 12 := .close 49 0x93b7b397b37697a576b19761754074b975a9b39893b795a7b3767183708397619540754087b974b975a9b39871837083506297616580954087b96084504276b1976193614031b196638476b1876143619641763196b8b19861844381908198418031
private theorem box9611_11_gram30_checked : box9611_11_gram30.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box9611_11_gram30_run (by decide +kernel)

def box9611_11_gram28 : Tree 12 := .split 4 0xb194b49696419041 1 8 (195853317081701) box9611_11_gram29 box9611_11_gram30
private theorem box9611_11_gram28_checked : box9611_11_gram28.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram27_left = true :=
  Tree.checkToFrom_split_eq box9611_11_gram28_run box9611_11_gram28_left_eq box9611_11_gram28_right_eq box9611_11_gram29_checked box9611_11_gram30_checked

private def box9611_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram27_right.bind (run row9611Orientation.signs 2 0xa1949041))).map Grid.toRows)
private def box9611_11_gram31_run0 : Option (Grid 12) := box9611_11_gram31_run0Rows.map Grid.ofRows
private theorem box9611_11_gram31_run0_eq : (box9611_11_gram27_right.bind (run row9611Orientation.signs 2 0xa1949041)) = box9611_11_gram31_run0 := by decide +kernel

private theorem box9611_11_gram31_run : box9611_11_gram27_right.bind (run row9611Orientation.signs 2 0xa1949041) = box9611_11_gram31_run0 :=
  box9611_11_gram31_run0_eq

private def box9611_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram31_run0 0 0 1 8 (195853317081701) false).map Grid.toRows)
private def box9611_11_gram31_left : Option (Grid 12) := box9611_11_gram31_leftRows.map Grid.ofRows
private theorem box9611_11_gram31_left_eq : splitChild? row9611Orientation.signs box9611_11_gram31_run0 0 0 1 8 (195853317081701) false = box9611_11_gram31_left := by decide +kernel

private def box9611_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram31_run0 0 0 1 8 (195853317081701) true).map Grid.toRows)
private def box9611_11_gram31_right : Option (Grid 12) := box9611_11_gram31_rightRows.map Grid.ofRows
private theorem box9611_11_gram31_right_eq : splitChild? row9611Orientation.signs box9611_11_gram31_run0 0 0 1 8 (195853317081701) true = box9611_11_gram31_right := by decide +kernel

private def box9611_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram31_left.bind (run row9611Orientation.signs 32 0x93b7b397b37697a5976375635362534276b193614361326165216321518095402130321075a951a9b194b364426321635062976132616031403163216580954021303210b4962163504276b163814361964176316031403132402130321096b8b198b186618421639681638143819081408198418031))).map Grid.toRows)
private def box9611_11_gram32_run0 : Option (Grid 12) := box9611_11_gram32_run0Rows.map Grid.ofRows
private theorem box9611_11_gram32_run0_eq : (box9611_11_gram31_left.bind (run row9611Orientation.signs 32 0x93b7b397b37697a5976375635362534276b193614361326165216321518095402130321075a951a9b194b364426321635062976132616031403163216580954021303210b4962163504276b163814361964176316031403132402130321096b8b198b186618421639681638143819081408198418031)) = box9611_11_gram32_run0 := by decide +kernel

private def box9611_11_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram32_run0.bind (run row9611Orientation.signs 27 0x93b7b397b37697a5976375635362534276b193614361326165216321518095402130321075a951a9b194b36442632163506297613261))).map Grid.toRows)
private def box9611_11_gram32_run32 : Option (Grid 12) := box9611_11_gram32_run32Rows.map Grid.ofRows
private theorem box9611_11_gram32_run32_eq : (box9611_11_gram32_run0.bind (run row9611Orientation.signs 27 0x93b7b397b37697a5976375635362534276b193614361326165216321518095402130321075a951a9b194b36442632163506297613261)) = box9611_11_gram32_run32 := by decide +kernel

private theorem box9611_11_gram32_run : box9611_11_gram31_left.bind (run row9611Orientation.signs 59 0x93b7b397b37697a5976375635362534276b193614361326165216321518095402130321075a951a9b194b364426321635062976132616031403163216580954021303210b4962163504276b163814361964176316031403132402130321096b8b198b186618421639681638143819081408198418031) = box9611_11_gram32_run32 :=
  run_from_eq row9611Orientation.signs 32 27 0x93b7b397b37697a5976375635362534276b193614361326165216321518095402130321075a951a9b194b364426321635062976132616031403163216580954021303210b4962163504276b163814361964176316031403132402130321096b8b198b186618421639681638143819081408198418031 box9611_11_gram32_run0_eq (box9611_11_gram32_run32_eq)

def box9611_11_gram32 : Tree 12 := .close 59 0x93b7b397b37697a5976375635362534276b193614361326165216321518095402130321075a951a9b194b364426321635062976132616031403163216580954021303210b4962163504276b163814361964176316031403132402130321096b8b198b186618421639681638143819081408198418031
private theorem box9611_11_gram32_checked : box9611_11_gram32.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box9611_11_gram32_run (by decide +kernel)

private def box9611_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram31_right.bind (run row9611Orientation.signs 32 0x507470834073706250627432603276b165b1b571b56172617651725160312130321087b974b975a951a951b8639893b795a7b37697a57083726342637163216376b175b1b57197618761b561b361936195412130321075a951a951b8639895a7b896b19698647163216396b176b175b1b5719761b56195402130321087b975a951a996b851b8b896b1969864b16490832163506276b19761b5619361603140316580954032402130321051a996b8b896b496b1966384608490832163504276b16381936143619641763140319540324096b8b598b198b1866384618451844381908198418031))).map Grid.toRows)
private def box9611_11_gram33_run0 : Option (Grid 12) := box9611_11_gram33_run0Rows.map Grid.ofRows
private theorem box9611_11_gram33_run0_eq : (box9611_11_gram31_right.bind (run row9611Orientation.signs 32 0x507470834073706250627432603276b165b1b571b56172617651725160312130321087b974b975a951a951b8639893b795a7b37697a57083726342637163216376b175b1b57197618761b561b361936195412130321075a951a951b8639895a7b896b19698647163216396b176b175b1b5719761b56195402130321087b975a951a996b851b8b896b1969864b16490832163506276b19761b5619361603140316580954032402130321051a996b8b896b496b1966384608490832163504276b16381936143619641763140319540324096b8b598b198b1866384618451844381908198418031)) = box9611_11_gram33_run0 := by decide +kernel

private def box9611_11_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram33_run0.bind (run row9611Orientation.signs 32 0x507470834073706250627432603276b165b1b571b56172617651725160312130321087b974b975a951a951b8639893b795a7b37697a57083726342637163216376b175b1b57197618761b561b361936195412130321075a951a951b8639895a7b896b19698647163216396b176b175b1b5719761b56195402130321087b975a951a996b851b8b896b1969864b16490832163506276b19761b561936160314031658095403240))).map Grid.toRows)
private def box9611_11_gram33_run32 : Option (Grid 12) := box9611_11_gram33_run32Rows.map Grid.ofRows
private theorem box9611_11_gram33_run32_eq : (box9611_11_gram33_run0.bind (run row9611Orientation.signs 32 0x507470834073706250627432603276b165b1b571b56172617651725160312130321087b974b975a951a951b8639893b795a7b37697a57083726342637163216376b175b1b57197618761b561b361936195412130321075a951a951b8639895a7b896b19698647163216396b176b175b1b5719761b56195402130321087b975a951a996b851b8b896b1969864b16490832163506276b19761b561936160314031658095403240)) = box9611_11_gram33_run32 := by decide +kernel

private def box9611_11_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram33_run32.bind (run row9611Orientation.signs 32 0x507470834073706250627432603276b165b1b571b56172617651725160312130321087b974b975a951a951b8639893b795a7b37697a57083726342637163216376b175b1b57197618761b561b361936195412130321075a951a951b8639895a7b896b1969864))).map Grid.toRows)
private def box9611_11_gram33_run64 : Option (Grid 12) := box9611_11_gram33_run64Rows.map Grid.ofRows
private theorem box9611_11_gram33_run64_eq : (box9611_11_gram33_run32.bind (run row9611Orientation.signs 32 0x507470834073706250627432603276b165b1b571b56172617651725160312130321087b974b975a951a951b8639893b795a7b37697a57083726342637163216376b175b1b57197618761b561b361936195412130321075a951a951b8639895a7b896b1969864)) = box9611_11_gram33_run64 := by decide +kernel

private def box9611_11_gram33_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram33_run64.bind (run row9611Orientation.signs 19 0x507470834073706250627432603276b165b1b571b56172617651725160312130321087b974b9))).map Grid.toRows)
private def box9611_11_gram33_run96 : Option (Grid 12) := box9611_11_gram33_run96Rows.map Grid.ofRows
private theorem box9611_11_gram33_run96_eq : (box9611_11_gram33_run64.bind (run row9611Orientation.signs 19 0x507470834073706250627432603276b165b1b571b56172617651725160312130321087b974b9)) = box9611_11_gram33_run96 := by decide +kernel

private theorem box9611_11_gram33_run : box9611_11_gram31_right.bind (run row9611Orientation.signs 115 0x507470834073706250627432603276b165b1b571b56172617651725160312130321087b974b975a951a951b8639893b795a7b37697a57083726342637163216376b175b1b57197618761b561b361936195412130321075a951a951b8639895a7b896b19698647163216396b176b175b1b5719761b56195402130321087b975a951a996b851b8b896b1969864b16490832163506276b19761b5619361603140316580954032402130321051a996b8b896b496b1966384608490832163504276b16381936143619641763140319540324096b8b598b198b1866384618451844381908198418031) = box9611_11_gram33_run96 :=
  run_from_eq row9611Orientation.signs 32 83 0x507470834073706250627432603276b165b1b571b56172617651725160312130321087b974b975a951a951b8639893b795a7b37697a57083726342637163216376b175b1b57197618761b561b361936195412130321075a951a951b8639895a7b896b19698647163216396b176b175b1b5719761b56195402130321087b975a951a996b851b8b896b1969864b16490832163506276b19761b5619361603140316580954032402130321051a996b8b896b496b1966384608490832163504276b16381936143619641763140319540324096b8b598b198b1866384618451844381908198418031 box9611_11_gram33_run0_eq (run_from_eq row9611Orientation.signs 32 51 0x507470834073706250627432603276b165b1b571b56172617651725160312130321087b974b975a951a951b8639893b795a7b37697a57083726342637163216376b175b1b57197618761b561b361936195412130321075a951a951b8639895a7b896b19698647163216396b176b175b1b5719761b56195402130321087b975a951a996b851b8b896b1969864b16490832163506276b19761b561936160314031658095403240 box9611_11_gram33_run32_eq (run_from_eq row9611Orientation.signs 32 19 0x507470834073706250627432603276b165b1b571b56172617651725160312130321087b974b975a951a951b8639893b795a7b37697a57083726342637163216376b175b1b57197618761b561b361936195412130321075a951a951b8639895a7b896b1969864 box9611_11_gram33_run64_eq (box9611_11_gram33_run96_eq)))

def box9611_11_gram33 : Tree 12 := .close 115 0x507470834073706250627432603276b165b1b571b56172617651725160312130321087b974b975a951a951b8639893b795a7b37697a57083726342637163216376b175b1b57197618761b561b361936195412130321075a951a951b8639895a7b896b19698647163216396b176b175b1b5719761b56195402130321087b975a951a996b851b8b896b1969864b16490832163506276b19761b5619361603140316580954032402130321051a996b8b896b496b1966384608490832163504276b16381936143619641763140319540324096b8b598b198b1866384618451844381908198418031
private theorem box9611_11_gram33_checked : box9611_11_gram33.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box9611_11_gram33_run (by decide +kernel)

def box9611_11_gram31 : Tree 12 := .split 2 0xa1949041 1 8 (195853317081701) box9611_11_gram32 box9611_11_gram33
private theorem box9611_11_gram31_checked : box9611_11_gram31.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram27_right = true :=
  Tree.checkToFrom_split_eq box9611_11_gram31_run box9611_11_gram31_left_eq box9611_11_gram31_right_eq box9611_11_gram32_checked box9611_11_gram33_checked

def box9611_11_gram27 : Tree 12 := .split 7 0x2130324050424031436161844381 1 9 (143719492372233) box9611_11_gram28 box9611_11_gram31
private theorem box9611_11_gram27_checked : box9611_11_gram27.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram25_right = true :=
  Tree.checkToFrom_split_eq box9611_11_gram27_run box9611_11_gram27_left_eq box9611_11_gram27_right_eq box9611_11_gram28_checked box9611_11_gram31_checked

def box9611_11_gram25 : Tree 12 := .split 2 0x40312140 1 8 (182007776513963) box9611_11_gram26 box9611_11_gram27
private theorem box9611_11_gram25_checked : box9611_11_gram25.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram24_left = true :=
  Tree.checkToFrom_split_eq box9611_11_gram25_run box9611_11_gram25_left_eq box9611_11_gram25_right_eq box9611_11_gram26_checked box9611_11_gram27_checked

private def box9611_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram24_right.bind (run row9611Orientation.signs 2 0x40312140))).map Grid.toRows)
private def box9611_11_gram34_run0 : Option (Grid 12) := box9611_11_gram34_run0Rows.map Grid.ofRows
private theorem box9611_11_gram34_run0_eq : (box9611_11_gram24_right.bind (run row9611Orientation.signs 2 0x40312140)) = box9611_11_gram34_run0 := by decide +kernel

private theorem box9611_11_gram34_run : box9611_11_gram24_right.bind (run row9611Orientation.signs 2 0x40312140) = box9611_11_gram34_run0 :=
  box9611_11_gram34_run0_eq

private def box9611_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram34_run0 0 0 1 8 (182007776513963) false).map Grid.toRows)
private def box9611_11_gram34_left : Option (Grid 12) := box9611_11_gram34_leftRows.map Grid.ofRows
private theorem box9611_11_gram34_left_eq : splitChild? row9611Orientation.signs box9611_11_gram34_run0 0 0 1 8 (182007776513963) false = box9611_11_gram34_left := by decide +kernel

private def box9611_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram34_run0 0 0 1 8 (182007776513963) true).map Grid.toRows)
private def box9611_11_gram34_right : Option (Grid 12) := box9611_11_gram34_rightRows.map Grid.ofRows
private theorem box9611_11_gram34_right_eq : splitChild? row9611Orientation.signs box9611_11_gram34_run0 0 0 1 8 (182007776513963) true = box9611_11_gram34_right := by decide +kernel

private def box9611_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram34_left.bind (run row9611Orientation.signs 17 0x20616031632121602130321021636032603121306320321021636031324061844381))).map Grid.toRows)
private def box9611_11_gram35_run0 : Option (Grid 12) := box9611_11_gram35_run0Rows.map Grid.ofRows
private theorem box9611_11_gram35_run0_eq : (box9611_11_gram34_left.bind (run row9611Orientation.signs 17 0x20616031632121602130321021636032603121306320321021636031324061844381)) = box9611_11_gram35_run0 := by decide +kernel

private theorem box9611_11_gram35_run : box9611_11_gram34_left.bind (run row9611Orientation.signs 17 0x20616031632121602130321021636032603121306320321021636031324061844381) = box9611_11_gram35_run0 :=
  box9611_11_gram35_run0_eq

def box9611_11_gram35 : Tree 12 := .close 17 0x20616031632121602130321021636032603121306320321021636031324061844381
private theorem box9611_11_gram35_checked : box9611_11_gram35.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram34_left = true :=
  Tree.checkToFrom_close_eq box9611_11_gram35_run (by decide +kernel)

private def box9611_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram34_right.bind (run row9611Orientation.signs 2 0x60316184))).map Grid.toRows)
private def box9611_11_gram36_run0 : Option (Grid 12) := box9611_11_gram36_run0Rows.map Grid.ofRows
private theorem box9611_11_gram36_run0_eq : (box9611_11_gram34_right.bind (run row9611Orientation.signs 2 0x60316184)) = box9611_11_gram36_run0 := by decide +kernel

private theorem box9611_11_gram36_run : box9611_11_gram34_right.bind (run row9611Orientation.signs 2 0x60316184) = box9611_11_gram36_run0 :=
  box9611_11_gram36_run0_eq

private def box9611_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram36_run0 0 0 1 9 (187705735890370) false).map Grid.toRows)
private def box9611_11_gram36_left : Option (Grid 12) := box9611_11_gram36_leftRows.map Grid.ofRows
private theorem box9611_11_gram36_left_eq : splitChild? row9611Orientation.signs box9611_11_gram36_run0 0 0 1 9 (187705735890370) false = box9611_11_gram36_left := by decide +kernel

private def box9611_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram36_run0 0 0 1 9 (187705735890370) true).map Grid.toRows)
private def box9611_11_gram36_right : Option (Grid 12) := box9611_11_gram36_rightRows.map Grid.ofRows
private theorem box9611_11_gram36_right_eq : splitChild? row9611Orientation.signs box9611_11_gram36_run0 0 0 1 9 (187705735890370) true = box9611_11_gram36_right := by decide +kernel

private def box9611_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram36_left.bind (run row9611Orientation.signs 1 0x9041))).map Grid.toRows)
private def box9611_11_gram37_run0 : Option (Grid 12) := box9611_11_gram37_run0Rows.map Grid.ofRows
private theorem box9611_11_gram37_run0_eq : (box9611_11_gram36_left.bind (run row9611Orientation.signs 1 0x9041)) = box9611_11_gram37_run0 := by decide +kernel

private theorem box9611_11_gram37_run : box9611_11_gram36_left.bind (run row9611Orientation.signs 1 0x9041) = box9611_11_gram37_run0 :=
  box9611_11_gram37_run0_eq

private def box9611_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram37_run0 0 0 1 8 (195853317081701) false).map Grid.toRows)
private def box9611_11_gram37_left : Option (Grid 12) := box9611_11_gram37_leftRows.map Grid.ofRows
private theorem box9611_11_gram37_left_eq : splitChild? row9611Orientation.signs box9611_11_gram37_run0 0 0 1 8 (195853317081701) false = box9611_11_gram37_left := by decide +kernel

private def box9611_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram37_run0 0 0 1 8 (195853317081701) true).map Grid.toRows)
private def box9611_11_gram37_right : Option (Grid 12) := box9611_11_gram37_rightRows.map Grid.ofRows
private theorem box9611_11_gram37_right_eq : splitChild? row9611Orientation.signs box9611_11_gram37_run0 0 0 1 8 (195853317081701) true = box9611_11_gram37_right := by decide +kernel

private def box9611_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram37_left.bind (run row9611Orientation.signs 32 0x50a9958690a5a074746370635062906160316521632121609540654021303210a4b974b951a996b851b8b8969586a194a0949864b16490649763216390635062603276b1ba713261603140316321b580658021303210a4b996b898b6b896b496b196b086a1942163638193614361964160313240b598b186618496816381438140818031))).map Grid.toRows)
private def box9611_11_gram38_run0 : Option (Grid 12) := box9611_11_gram38_run0Rows.map Grid.ofRows
private theorem box9611_11_gram38_run0_eq : (box9611_11_gram37_left.bind (run row9611Orientation.signs 32 0x50a9958690a5a074746370635062906160316521632121609540654021303210a4b974b951a996b851b8b8969586a194a0949864b16490649763216390635062603276b1ba713261603140316321b580658021303210a4b996b898b6b896b496b196b086a1942163638193614361964160313240b598b186618496816381438140818031)) = box9611_11_gram38_run0 := by decide +kernel

private def box9611_11_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram38_run0.bind (run row9611Orientation.signs 32 0x50a9958690a5a074746370635062906160316521632121609540654021303210a4b974b951a996b851b8b8969586a194a0949864b16490649763216390635062603276b1))).map Grid.toRows)
private def box9611_11_gram38_run32 : Option (Grid 12) := box9611_11_gram38_run32Rows.map Grid.ofRows
private theorem box9611_11_gram38_run32_eq : (box9611_11_gram38_run0.bind (run row9611Orientation.signs 32 0x50a9958690a5a074746370635062906160316521632121609540654021303210a4b974b951a996b851b8b8969586a194a0949864b16490649763216390635062603276b1)) = box9611_11_gram38_run32 := by decide +kernel

private def box9611_11_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram38_run32.bind (run row9611Orientation.signs 2 0x50a99586))).map Grid.toRows)
private def box9611_11_gram38_run64 : Option (Grid 12) := box9611_11_gram38_run64Rows.map Grid.ofRows
private theorem box9611_11_gram38_run64_eq : (box9611_11_gram38_run32.bind (run row9611Orientation.signs 2 0x50a99586)) = box9611_11_gram38_run64 := by decide +kernel

private theorem box9611_11_gram38_run : box9611_11_gram37_left.bind (run row9611Orientation.signs 66 0x50a9958690a5a074746370635062906160316521632121609540654021303210a4b974b951a996b851b8b8969586a194a0949864b16490649763216390635062603276b1ba713261603140316321b580658021303210a4b996b898b6b896b496b196b086a1942163638193614361964160313240b598b186618496816381438140818031) = box9611_11_gram38_run64 :=
  run_from_eq row9611Orientation.signs 32 34 0x50a9958690a5a074746370635062906160316521632121609540654021303210a4b974b951a996b851b8b8969586a194a0949864b16490649763216390635062603276b1ba713261603140316321b580658021303210a4b996b898b6b896b496b196b086a1942163638193614361964160313240b598b186618496816381438140818031 box9611_11_gram38_run0_eq (run_from_eq row9611Orientation.signs 32 2 0x50a9958690a5a074746370635062906160316521632121609540654021303210a4b974b951a996b851b8b8969586a194a0949864b16490649763216390635062603276b1 box9611_11_gram38_run32_eq (box9611_11_gram38_run64_eq))

def box9611_11_gram38 : Tree 12 := .close 66 0x50a9958690a5a074746370635062906160316521632121609540654021303210a4b974b951a996b851b8b8969586a194a0949864b16490649763216390635062603276b1ba713261603140316321b580658021303210a4b996b898b6b896b496b196b086a1942163638193614361964160313240b598b186618496816381438140818031
private theorem box9611_11_gram38_checked : box9611_11_gram38.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram37_left = true :=
  Tree.checkToFrom_close_eq box9611_11_gram38_run (by decide +kernel)

private def box9611_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram37_right.bind (run row9611Orientation.signs 19 0x51a951b8b896b1969586a1949864916496b1b56196416580b198b18651946184518496818031))).map Grid.toRows)
private def box9611_11_gram39_run0 : Option (Grid 12) := box9611_11_gram39_run0Rows.map Grid.ofRows
private theorem box9611_11_gram39_run0_eq : (box9611_11_gram37_right.bind (run row9611Orientation.signs 19 0x51a951b8b896b1969586a1949864916496b1b56196416580b198b18651946184518496818031)) = box9611_11_gram39_run0 := by decide +kernel

private theorem box9611_11_gram39_run : box9611_11_gram37_right.bind (run row9611Orientation.signs 19 0x51a951b8b896b1969586a1949864916496b1b56196416580b198b18651946184518496818031) = box9611_11_gram39_run0 :=
  box9611_11_gram39_run0_eq

def box9611_11_gram39 : Tree 12 := .close 19 0x51a951b8b896b1969586a1949864916496b1b56196416580b198b18651946184518496818031
private theorem box9611_11_gram39_checked : box9611_11_gram39.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram37_right = true :=
  Tree.checkToFrom_close_eq box9611_11_gram39_run (by decide +kernel)

def box9611_11_gram37 : Tree 12 := .split 1 0x9041 1 8 (195853317081701) box9611_11_gram38 box9611_11_gram39
private theorem box9611_11_gram37_checked : box9611_11_gram37.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram36_left = true :=
  Tree.checkToFrom_split_eq box9611_11_gram37_run box9611_11_gram37_left_eq box9611_11_gram37_right_eq box9611_11_gram38_checked box9611_11_gram39_checked

private def box9611_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram36_right.bind (run row9611Orientation.signs 12 0xb196b18661949164964196b898b6b8966194916496419681))).map Grid.toRows)
private def box9611_11_gram40_run0 : Option (Grid 12) := box9611_11_gram40_run0Rows.map Grid.ofRows
private theorem box9611_11_gram40_run0_eq : (box9611_11_gram36_right.bind (run row9611Orientation.signs 12 0xb196b18661949164964196b898b6b8966194916496419681)) = box9611_11_gram40_run0 := by decide +kernel

private theorem box9611_11_gram40_run : box9611_11_gram36_right.bind (run row9611Orientation.signs 12 0xb196b18661949164964196b898b6b8966194916496419681) = box9611_11_gram40_run0 :=
  box9611_11_gram40_run0_eq

def box9611_11_gram40 : Tree 12 := .close 12 0xb196b18661949164964196b898b6b8966194916496419681
private theorem box9611_11_gram40_checked : box9611_11_gram40.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box9611_11_gram40_run (by decide +kernel)

def box9611_11_gram36 : Tree 12 := .split 2 0x60316184 1 9 (187705735890370) box9611_11_gram37 box9611_11_gram40
private theorem box9611_11_gram36_checked : box9611_11_gram36.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram34_right = true :=
  Tree.checkToFrom_split_eq box9611_11_gram36_run box9611_11_gram36_left_eq box9611_11_gram36_right_eq box9611_11_gram37_checked box9611_11_gram40_checked

def box9611_11_gram34 : Tree 12 := .split 2 0x40312140 1 8 (182007776513963) box9611_11_gram35 box9611_11_gram36
private theorem box9611_11_gram34_checked : box9611_11_gram34.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram24_right = true :=
  Tree.checkToFrom_split_eq box9611_11_gram34_run box9611_11_gram34_left_eq box9611_11_gram34_right_eq box9611_11_gram35_checked box9611_11_gram36_checked

def box9611_11_gram24 : Tree 12 := .split 2 0x43616184 1 9 (165712614131302) box9611_11_gram25 box9611_11_gram34
private theorem box9611_11_gram24_checked : box9611_11_gram24.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box9611_11_gram24_run box9611_11_gram24_left_eq box9611_11_gram24_right_eq box9611_11_gram25_checked box9611_11_gram34_checked

def box9611_11_gram22 : Tree 12 := .split 9 0x814343104031431040314310403143104031 1 8 (154316695378488) box9611_11_gram23 box9611_11_gram24
theorem box9611_11_gram22_checked : box9611_11_gram22.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box9611_11_gram22_run box9611_11_gram22_left_eq box9611_11_gram22_right_eq box9611_11_gram23_checked box9611_11_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
