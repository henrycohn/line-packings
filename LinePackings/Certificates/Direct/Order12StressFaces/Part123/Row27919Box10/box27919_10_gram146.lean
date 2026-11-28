module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box10.Bounds

/-! # Gram checks for row 27919 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_10_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram100_right.bind (run row27919Orientation.signs 20 0x32109783428185215021987021303210978382739753703221303210984021303210807332717031))).map Grid.toRows)
private def box27919_10_gram146_run0 : Option (Grid 12) := box27919_10_gram146_run0Rows.map Grid.ofRows
private theorem box27919_10_gram146_run0_eq : (box27919_10_gram100_right.bind (run row27919Orientation.signs 20 0x32109783428185215021987021303210978382739753703221303210984021303210807332717031)) = box27919_10_gram146_run0 := by decide +kernel

private theorem box27919_10_gram146_run : box27919_10_gram100_right.bind (run row27919Orientation.signs 20 0x32109783428185215021987021303210978382739753703221303210984021303210807332717031) = box27919_10_gram146_run0 :=
  box27919_10_gram146_run0_eq

private def box27919_10_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram146_run0 0 0 1 7 (-92325316922573) false).map Grid.toRows)
private def box27919_10_gram146_left : Option (Grid 12) := box27919_10_gram146_leftRows.map Grid.ofRows
private theorem box27919_10_gram146_left_eq : splitChild? row27919Orientation.signs box27919_10_gram146_run0 0 0 1 7 (-92325316922573) false = box27919_10_gram146_left := by decide +kernel

private def box27919_10_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram146_run0 0 0 1 7 (-92325316922573) true).map Grid.toRows)
private def box27919_10_gram146_right : Option (Grid 12) := box27919_10_gram146_rightRows.map Grid.ofRows
private theorem box27919_10_gram146_right_eq : splitChild? row27919Orientation.signs box27919_10_gram146_run0 0 0 1 7 (-92325316922573) true = box27919_10_gram146_right := by decide +kernel

private def box27919_10_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram146_left.bind (run row27919Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27919_10_gram147_run0 : Option (Grid 12) := box27919_10_gram147_run0Rows.map Grid.ofRows
private theorem box27919_10_gram147_run0_eq : (box27919_10_gram146_left.bind (run row27919Orientation.signs 3 0x321021733271)) = box27919_10_gram147_run0 := by decide +kernel

private theorem box27919_10_gram147_run : box27919_10_gram146_left.bind (run row27919Orientation.signs 3 0x321021733271) = box27919_10_gram147_run0 :=
  box27919_10_gram147_run0_eq

def box27919_10_gram147 : Tree 12 := .close 3 0x321021733271
private theorem box27919_10_gram147_checked : box27919_10_gram147.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram146_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram147_run (by decide +kernel)

private def box27919_10_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram146_right.bind (run row27919Orientation.signs 1 0x4350))).map Grid.toRows)
private def box27919_10_gram148_run0 : Option (Grid 12) := box27919_10_gram148_run0Rows.map Grid.ofRows
private theorem box27919_10_gram148_run0_eq : (box27919_10_gram146_right.bind (run row27919Orientation.signs 1 0x4350)) = box27919_10_gram148_run0 := by decide +kernel

private theorem box27919_10_gram148_run : box27919_10_gram146_right.bind (run row27919Orientation.signs 1 0x4350) = box27919_10_gram148_run0 :=
  box27919_10_gram148_run0_eq

private def box27919_10_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram148_run0 0 0 3 7 (104663326036354) false).map Grid.toRows)
private def box27919_10_gram148_left : Option (Grid 12) := box27919_10_gram148_leftRows.map Grid.ofRows
private theorem box27919_10_gram148_left_eq : splitChild? row27919Orientation.signs box27919_10_gram148_run0 0 0 3 7 (104663326036354) false = box27919_10_gram148_left := by decide +kernel

private def box27919_10_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram148_run0 0 0 3 7 (104663326036354) true).map Grid.toRows)
private def box27919_10_gram148_right : Option (Grid 12) := box27919_10_gram148_rightRows.map Grid.ofRows
private theorem box27919_10_gram148_right_eq : splitChild? row27919Orientation.signs box27919_10_gram148_run0 0 0 3 7 (104663326036354) true = box27919_10_gram148_right := by decide +kernel

private def box27919_10_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram148_left.bind (run row27919Orientation.signs 3 0x957397839873))).map Grid.toRows)
private def box27919_10_gram149_run0 : Option (Grid 12) := box27919_10_gram149_run0Rows.map Grid.ofRows
private theorem box27919_10_gram149_run0_eq : (box27919_10_gram148_left.bind (run row27919Orientation.signs 3 0x957397839873)) = box27919_10_gram149_run0 := by decide +kernel

private theorem box27919_10_gram149_run : box27919_10_gram148_left.bind (run row27919Orientation.signs 3 0x957397839873) = box27919_10_gram149_run0 :=
  box27919_10_gram149_run0_eq

private def box27919_10_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram149_run0 0 0 1 7 (-81005383912853) false).map Grid.toRows)
private def box27919_10_gram149_left : Option (Grid 12) := box27919_10_gram149_leftRows.map Grid.ofRows
private theorem box27919_10_gram149_left_eq : splitChild? row27919Orientation.signs box27919_10_gram149_run0 0 0 1 7 (-81005383912853) false = box27919_10_gram149_left := by decide +kernel

private def box27919_10_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram149_run0 0 0 1 7 (-81005383912853) true).map Grid.toRows)
private def box27919_10_gram149_right : Option (Grid 12) := box27919_10_gram149_rightRows.map Grid.ofRows
private theorem box27919_10_gram149_right_eq : splitChild? row27919Orientation.signs box27919_10_gram149_run0 0 0 1 7 (-81005383912853) true = box27919_10_gram149_right := by decide +kernel

private def box27919_10_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram149_left.bind (run row27919Orientation.signs 19 0x2086827360828062602132108073618261526582857382732130321021308271527132717031))).map Grid.toRows)
private def box27919_10_gram150_run0 : Option (Grid 12) := box27919_10_gram150_run0Rows.map Grid.ofRows
private theorem box27919_10_gram150_run0_eq : (box27919_10_gram149_left.bind (run row27919Orientation.signs 19 0x2086827360828062602132108073618261526582857382732130321021308271527132717031)) = box27919_10_gram150_run0 := by decide +kernel

private theorem box27919_10_gram150_run : box27919_10_gram149_left.bind (run row27919Orientation.signs 19 0x2086827360828062602132108073618261526582857382732130321021308271527132717031) = box27919_10_gram150_run0 :=
  box27919_10_gram150_run0_eq

def box27919_10_gram150 : Tree 12 := .close 19 0x2086827360828062602132108073618261526582857382732130321021308271527132717031
private theorem box27919_10_gram150_checked : box27919_10_gram150.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram149_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram150_run (by decide +kernel)

private def box27919_10_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram149_right.bind (run row27919Orientation.signs 10 0xb397b753b397b78594758573b753975354715371))).map Grid.toRows)
private def box27919_10_gram151_run0 : Option (Grid 12) := box27919_10_gram151_run0Rows.map Grid.ofRows
private theorem box27919_10_gram151_run0_eq : (box27919_10_gram149_right.bind (run row27919Orientation.signs 10 0xb397b753b397b78594758573b753975354715371)) = box27919_10_gram151_run0 := by decide +kernel

private theorem box27919_10_gram151_run : box27919_10_gram149_right.bind (run row27919Orientation.signs 10 0xb397b753b397b78594758573b753975354715371) = box27919_10_gram151_run0 :=
  box27919_10_gram151_run0_eq

private def box27919_10_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram151_run0 0 0 3 7 (98930639809775) false).map Grid.toRows)
private def box27919_10_gram151_left : Option (Grid 12) := box27919_10_gram151_leftRows.map Grid.ofRows
private theorem box27919_10_gram151_left_eq : splitChild? row27919Orientation.signs box27919_10_gram151_run0 0 0 3 7 (98930639809775) false = box27919_10_gram151_left := by decide +kernel

private def box27919_10_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram151_run0 0 0 3 7 (98930639809775) true).map Grid.toRows)
private def box27919_10_gram151_right : Option (Grid 12) := box27919_10_gram151_rightRows.map Grid.ofRows
private theorem box27919_10_gram151_right_eq : splitChild? row27919Orientation.signs box27919_10_gram151_run0 0 0 3 7 (98930639809775) true = box27919_10_gram151_right := by decide +kernel

private def box27919_10_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram151_left.bind (run row27919Orientation.signs 32 0x91a2a1929172a2818271a890a1902130329792a5a574a174a793a543a043a062a352608161a8529792a5a395a295a574a174a8939273a543a352a842a791321061b8a395a2956184a574a274a174957392739173a79184715271427140312180a8b9a194978398738273917381739073807397539253537143717031))).map Grid.toRows)
private def box27919_10_gram152_run0 : Option (Grid 12) := box27919_10_gram152_run0Rows.map Grid.ofRows
private theorem box27919_10_gram152_run0_eq : (box27919_10_gram151_left.bind (run row27919Orientation.signs 32 0x91a2a1929172a2818271a890a1902130329792a5a574a174a793a543a043a062a352608161a8529792a5a395a295a574a174a8939273a543a352a842a791321061b8a395a2956184a574a274a174957392739173a79184715271427140312180a8b9a194978398738273917381739073807397539253537143717031)) = box27919_10_gram152_run0 := by decide +kernel

private def box27919_10_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram152_run0.bind (run row27919Orientation.signs 30 0x91a2a1929172a2818271a890a1902130329792a5a574a174a793a543a043a062a352608161a8529792a5a395a295a574a174a8939273a543a352a842))).map Grid.toRows)
private def box27919_10_gram152_run32 : Option (Grid 12) := box27919_10_gram152_run32Rows.map Grid.ofRows
private theorem box27919_10_gram152_run32_eq : (box27919_10_gram152_run0.bind (run row27919Orientation.signs 30 0x91a2a1929172a2818271a890a1902130329792a5a574a174a793a543a043a062a352608161a8529792a5a395a295a574a174a8939273a543a352a842)) = box27919_10_gram152_run32 := by decide +kernel

private theorem box27919_10_gram152_run : box27919_10_gram151_left.bind (run row27919Orientation.signs 62 0x91a2a1929172a2818271a890a1902130329792a5a574a174a793a543a043a062a352608161a8529792a5a395a295a574a174a8939273a543a352a842a791321061b8a395a2956184a574a274a174957392739173a79184715271427140312180a8b9a194978398738273917381739073807397539253537143717031) = box27919_10_gram152_run32 :=
  run_from_eq row27919Orientation.signs 32 30 0x91a2a1929172a2818271a890a1902130329792a5a574a174a793a543a043a062a352608161a8529792a5a395a295a574a174a8939273a543a352a842a791321061b8a395a2956184a574a274a174957392739173a79184715271427140312180a8b9a194978398738273917381739073807397539253537143717031 box27919_10_gram152_run0_eq (box27919_10_gram152_run32_eq)

def box27919_10_gram152 : Tree 12 := .close 62 0x91a2a1929172a2818271a890a1902130329792a5a574a174a793a543a043a062a352608161a8529792a5a395a295a574a174a8939273a543a352a842a791321061b8a395a2956184a574a274a174957392739173a79184715271427140312180a8b9a194978398738273917381739073807397539253537143717031
private theorem box27919_10_gram152_checked : box27919_10_gram152.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram151_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram152_run (by decide +kernel)

private def box27919_10_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram151_right.bind (run row27919Orientation.signs 32 0x3210329721b692a5b175a574b753a5436182a3526152a791b781b281527121303210b397a395a295b1756184a574a274a1749573b7536582a791847142712130b397b785a194978385739273827391738173b7539753537143713271))).map Grid.toRows)
private def box27919_10_gram153_run0 : Option (Grid 12) := box27919_10_gram153_run0Rows.map Grid.ofRows
private theorem box27919_10_gram153_run0_eq : (box27919_10_gram151_right.bind (run row27919Orientation.signs 32 0x3210329721b692a5b175a574b753a5436182a3526152a791b781b281527121303210b397a395a295b1756184a574a274a1749573b7536582a791847142712130b397b785a194978385739273827391738173b7539753537143713271)) = box27919_10_gram153_run0 := by decide +kernel

private def box27919_10_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram153_run0.bind (run row27919Orientation.signs 14 0x3210329721b692a5b175a574b753a5436182a3526152a791b781b281))).map Grid.toRows)
private def box27919_10_gram153_run32 : Option (Grid 12) := box27919_10_gram153_run32Rows.map Grid.ofRows
private theorem box27919_10_gram153_run32_eq : (box27919_10_gram153_run0.bind (run row27919Orientation.signs 14 0x3210329721b692a5b175a574b753a5436182a3526152a791b781b281)) = box27919_10_gram153_run32 := by decide +kernel

private theorem box27919_10_gram153_run : box27919_10_gram151_right.bind (run row27919Orientation.signs 46 0x3210329721b692a5b175a574b753a5436182a3526152a791b781b281527121303210b397a395a295b1756184a574a274a1749573b7536582a791847142712130b397b785a194978385739273827391738173b7539753537143713271) = box27919_10_gram153_run32 :=
  run_from_eq row27919Orientation.signs 32 14 0x3210329721b692a5b175a574b753a5436182a3526152a791b781b281527121303210b397a395a295b1756184a574a274a1749573b7536582a791847142712130b397b785a194978385739273827391738173b7539753537143713271 box27919_10_gram153_run0_eq (box27919_10_gram153_run32_eq)

def box27919_10_gram153 : Tree 12 := .close 46 0x3210329721b692a5b175a574b753a5436182a3526152a791b781b281527121303210b397a395a295b1756184a574a274a1749573b7536582a791847142712130b397b785a194978385739273827391738173b7539753537143713271
private theorem box27919_10_gram153_checked : box27919_10_gram153.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram151_right = true :=
  Tree.checkToFrom_close_eq box27919_10_gram153_run (by decide +kernel)

def box27919_10_gram151 : Tree 12 := .split 10 0xb397b753b397b78594758573b753975354715371 3 7 (98930639809775) box27919_10_gram152 box27919_10_gram153
private theorem box27919_10_gram151_checked : box27919_10_gram151.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram149_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram151_run box27919_10_gram151_left_eq box27919_10_gram151_right_eq box27919_10_gram152_checked box27919_10_gram153_checked

def box27919_10_gram149 : Tree 12 := .split 3 0x957397839873 1 7 (-81005383912853) box27919_10_gram150 box27919_10_gram151
private theorem box27919_10_gram149_checked : box27919_10_gram149.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram148_left = true :=
  Tree.checkToFrom_split_eq box27919_10_gram149_run box27919_10_gram149_left_eq box27919_10_gram149_right_eq box27919_10_gram150_checked box27919_10_gram151_checked

private def box27919_10_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram148_right.bind (run row27919Orientation.signs 27 0x208660828062608161738073618261526052703252718193917350436582859021309175978398738573827380736372437132717031))).map Grid.toRows)
private def box27919_10_gram154_run0 : Option (Grid 12) := box27919_10_gram154_run0Rows.map Grid.ofRows
private theorem box27919_10_gram154_run0_eq : (box27919_10_gram148_right.bind (run row27919Orientation.signs 27 0x208660828062608161738073618261526052703252718193917350436582859021309175978398738573827380736372437132717031)) = box27919_10_gram154_run0 := by decide +kernel

private theorem box27919_10_gram154_run : box27919_10_gram148_right.bind (run row27919Orientation.signs 27 0x208660828062608161738073618261526052703252718193917350436582859021309175978398738573827380736372437132717031) = box27919_10_gram154_run0 :=
  box27919_10_gram154_run0_eq

def box27919_10_gram154 : Tree 12 := .close 27 0x208660828062608161738073618261526052703252718193917350436582859021309175978398738573827380736372437132717031
private theorem box27919_10_gram154_checked : box27919_10_gram154.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram148_right = true :=
  Tree.checkToFrom_close_eq box27919_10_gram154_run (by decide +kernel)

def box27919_10_gram148 : Tree 12 := .split 1 0x4350 3 7 (104663326036354) box27919_10_gram149 box27919_10_gram154
private theorem box27919_10_gram148_checked : box27919_10_gram148.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram146_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram148_run box27919_10_gram148_left_eq box27919_10_gram148_right_eq box27919_10_gram149_checked box27919_10_gram154_checked

def box27919_10_gram146 : Tree 12 := .split 20 0x32109783428185215021987021303210978382739753703221303210984021303210807332717031 1 7 (-92325316922573) box27919_10_gram147 box27919_10_gram148
theorem box27919_10_gram146_checked : box27919_10_gram146.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram100_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram146_run box27919_10_gram146_left_eq box27919_10_gram146_right_eq box27919_10_gram147_checked box27919_10_gram148_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
