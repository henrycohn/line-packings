module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box13.Bounds

/-! # Gram checks for row 30243 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30243_13_gram32_run : box30243_13_gram0_right.bind (run row30243Orientation.signs 0 0x0) = box30243_13_gram0_right :=
  run_from_zero row30243Orientation.signs 0 box30243_13_gram0_right

private def box30243_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram0_right 0 0 3 4 (140003622414218) false).map Grid.toRows)
private def box30243_13_gram32_left : Option (Grid 12) := box30243_13_gram32_leftRows.map Grid.ofRows
private theorem box30243_13_gram32_left_eq : splitChild? row30243Orientation.signs box30243_13_gram0_right 0 0 3 4 (140003622414218) false = box30243_13_gram32_left := by decide +kernel

private def box30243_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram0_right 0 0 3 4 (140003622414218) true).map Grid.toRows)
private def box30243_13_gram32_right : Option (Grid 12) := box30243_13_gram32_rightRows.map Grid.ofRows
private theorem box30243_13_gram32_right_eq : splitChild? row30243Orientation.signs box30243_13_gram0_right 0 0 3 4 (140003622414218) true = box30243_13_gram32_right := by decide +kernel

private theorem box30243_13_gram33_run : box30243_13_gram32_left.bind (run row30243Orientation.signs 0 0x0) = box30243_13_gram32_left :=
  run_from_zero row30243Orientation.signs 0 box30243_13_gram32_left

private def box30243_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram32_left 0 0 1 3 (83724758137813) false).map Grid.toRows)
private def box30243_13_gram33_left : Option (Grid 12) := box30243_13_gram33_leftRows.map Grid.ofRows
private theorem box30243_13_gram33_left_eq : splitChild? row30243Orientation.signs box30243_13_gram32_left 0 0 1 3 (83724758137813) false = box30243_13_gram33_left := by decide +kernel

private def box30243_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram32_left 0 0 1 3 (83724758137813) true).map Grid.toRows)
private def box30243_13_gram33_right : Option (Grid 12) := box30243_13_gram33_rightRows.map Grid.ofRows
private theorem box30243_13_gram33_right_eq : splitChild? row30243Orientation.signs box30243_13_gram32_left 0 0 1 3 (83724758137813) true = box30243_13_gram33_right := by decide +kernel

private def box30243_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram33_left.bind (run row30243Orientation.signs 1 0x7183))).map Grid.toRows)
private def box30243_13_gram34_run0 : Option (Grid 12) := box30243_13_gram34_run0Rows.map Grid.ofRows
private theorem box30243_13_gram34_run0_eq : (box30243_13_gram33_left.bind (run row30243Orientation.signs 1 0x7183)) = box30243_13_gram34_run0 := by decide +kernel

private theorem box30243_13_gram34_run : box30243_13_gram33_left.bind (run row30243Orientation.signs 1 0x7183) = box30243_13_gram34_run0 :=
  box30243_13_gram34_run0_eq

private def box30243_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram34_run0 0 0 3 4 (105525440703540) false).map Grid.toRows)
private def box30243_13_gram34_left : Option (Grid 12) := box30243_13_gram34_leftRows.map Grid.ofRows
private theorem box30243_13_gram34_left_eq : splitChild? row30243Orientation.signs box30243_13_gram34_run0 0 0 3 4 (105525440703540) false = box30243_13_gram34_left := by decide +kernel

private def box30243_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram34_run0 0 0 3 4 (105525440703540) true).map Grid.toRows)
private def box30243_13_gram34_right : Option (Grid 12) := box30243_13_gram34_rightRows.map Grid.ofRows
private theorem box30243_13_gram34_right_eq : splitChild? row30243Orientation.signs box30243_13_gram34_run0 0 0 3 4 (105525440703540) true = box30243_13_gram34_right := by decide +kernel

private def box30243_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram34_left.bind (run row30243Orientation.signs 2 0x54836430))).map Grid.toRows)
private def box30243_13_gram35_run0 : Option (Grid 12) := box30243_13_gram35_run0Rows.map Grid.ofRows
private theorem box30243_13_gram35_run0_eq : (box30243_13_gram34_left.bind (run row30243Orientation.signs 2 0x54836430)) = box30243_13_gram35_run0 := by decide +kernel

private theorem box30243_13_gram35_run : box30243_13_gram34_left.bind (run row30243Orientation.signs 2 0x54836430) = box30243_13_gram35_run0 :=
  box30243_13_gram35_run0_eq

private def box30243_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram35_run0 0 0 1 3 (55703525120070) false).map Grid.toRows)
private def box30243_13_gram35_left : Option (Grid 12) := box30243_13_gram35_leftRows.map Grid.ofRows
private theorem box30243_13_gram35_left_eq : splitChild? row30243Orientation.signs box30243_13_gram35_run0 0 0 1 3 (55703525120070) false = box30243_13_gram35_left := by decide +kernel

private def box30243_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram35_run0 0 0 1 3 (55703525120070) true).map Grid.toRows)
private def box30243_13_gram35_right : Option (Grid 12) := box30243_13_gram35_rightRows.map Grid.ofRows
private theorem box30243_13_gram35_right_eq : splitChild? row30243Orientation.signs box30243_13_gram35_run0 0 0 1 3 (55703525120070) true = box30243_13_gram35_right := by decide +kernel

private def box30243_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram35_left.bind (run row30243Orientation.signs 18 0x914393819143938191439381914393819143938191439381b4a881759184845371535431))).map Grid.toRows)
private def box30243_13_gram36_run0 : Option (Grid 12) := box30243_13_gram36_run0Rows.map Grid.ofRows
private theorem box30243_13_gram36_run0_eq : (box30243_13_gram35_left.bind (run row30243Orientation.signs 18 0x914393819143938191439381914393819143938191439381b4a881759184845371535431)) = box30243_13_gram36_run0 := by decide +kernel

private theorem box30243_13_gram36_run : box30243_13_gram35_left.bind (run row30243Orientation.signs 18 0x914393819143938191439381914393819143938191439381b4a881759184845371535431) = box30243_13_gram36_run0 :=
  box30243_13_gram36_run0_eq

private def box30243_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram36_run0 0 0 3 4 (88286349848201) false).map Grid.toRows)
private def box30243_13_gram36_left : Option (Grid 12) := box30243_13_gram36_leftRows.map Grid.ofRows
private theorem box30243_13_gram36_left_eq : splitChild? row30243Orientation.signs box30243_13_gram36_run0 0 0 3 4 (88286349848201) false = box30243_13_gram36_left := by decide +kernel

private def box30243_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram36_run0 0 0 3 4 (88286349848201) true).map Grid.toRows)
private def box30243_13_gram36_right : Option (Grid 12) := box30243_13_gram36_rightRows.map Grid.ofRows
private theorem box30243_13_gram36_right_eq : splitChild? row30243Orientation.signs box30243_13_gram36_run0 0 0 3 4 (88286349848201) true = box30243_13_gram36_right := by decide +kernel

private def box30243_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram36_left.bind (run row30243Orientation.signs 9 0x938191439381a17474536053914350434031))).map Grid.toRows)
private def box30243_13_gram37_run0 : Option (Grid 12) := box30243_13_gram37_run0Rows.map Grid.ofRows
private theorem box30243_13_gram37_run0_eq : (box30243_13_gram36_left.bind (run row30243Orientation.signs 9 0x938191439381a17474536053914350434031)) = box30243_13_gram37_run0 := by decide +kernel

private theorem box30243_13_gram37_run : box30243_13_gram36_left.bind (run row30243Orientation.signs 9 0x938191439381a17474536053914350434031) = box30243_13_gram37_run0 :=
  box30243_13_gram37_run0_eq

private def box30243_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram37_run0 0 0 1 3 (41692908611199) false).map Grid.toRows)
private def box30243_13_gram37_left : Option (Grid 12) := box30243_13_gram37_leftRows.map Grid.ofRows
private theorem box30243_13_gram37_left_eq : splitChild? row30243Orientation.signs box30243_13_gram37_run0 0 0 1 3 (41692908611199) false = box30243_13_gram37_left := by decide +kernel

private def box30243_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram37_run0 0 0 1 3 (41692908611199) true).map Grid.toRows)
private def box30243_13_gram37_right : Option (Grid 12) := box30243_13_gram37_rightRows.map Grid.ofRows
private theorem box30243_13_gram37_right_eq : splitChild? row30243Orientation.signs box30243_13_gram37_run0 0 0 1 3 (41692908611199) true = box30243_13_gram37_right := by decide +kernel

private def box30243_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram37_left.bind (run row30243Orientation.signs 32 0x96baa6b9a9b6a9749783a97396737453a681768193419631863154316130a6b93194a984a174a35497837483a97384538491a381938193419631a574a17497837483914384919381934181757453715391439381a341934154316130))).map Grid.toRows)
private def box30243_13_gram38_run0 : Option (Grid 12) := box30243_13_gram38_run0Rows.map Grid.ofRows
private theorem box30243_13_gram38_run0_eq : (box30243_13_gram37_left.bind (run row30243Orientation.signs 32 0x96baa6b9a9b6a9749783a97396737453a681768193419631863154316130a6b93194a984a174a35497837483a97384538491a381938193419631a574a17497837483914384919381934181757453715391439381a341934154316130)) = box30243_13_gram38_run0 := by decide +kernel

private def box30243_13_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram38_run0.bind (run row30243Orientation.signs 14 0x96baa6b9a9b6a9749783a97396737453a68176819341963186315431))).map Grid.toRows)
private def box30243_13_gram38_run32 : Option (Grid 12) := box30243_13_gram38_run32Rows.map Grid.ofRows
private theorem box30243_13_gram38_run32_eq : (box30243_13_gram38_run0.bind (run row30243Orientation.signs 14 0x96baa6b9a9b6a9749783a97396737453a68176819341963186315431)) = box30243_13_gram38_run32 := by decide +kernel

private theorem box30243_13_gram38_run : box30243_13_gram37_left.bind (run row30243Orientation.signs 46 0x96baa6b9a9b6a9749783a97396737453a681768193419631863154316130a6b93194a984a174a35497837483a97384538491a381938193419631a574a17497837483914384919381934181757453715391439381a341934154316130) = box30243_13_gram38_run32 :=
  run_from_eq row30243Orientation.signs 32 14 0x96baa6b9a9b6a9749783a97396737453a681768193419631863154316130a6b93194a984a174a35497837483a97384538491a381938193419631a574a17497837483914384919381934181757453715391439381a341934154316130 box30243_13_gram38_run0_eq (box30243_13_gram38_run32_eq)

def box30243_13_gram38 : Tree 12 := .close 46 0x96baa6b9a9b6a9749783a97396737453a681768193419631863154316130a6b93194a984a174a35497837483a97384538491a381938193419631a574a17497837483914384919381934181757453715391439381a341934154316130
private theorem box30243_13_gram38_checked : box30243_13_gram38.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram37_left = true :=
  Tree.checkToFrom_close_eq box30243_13_gram38_run (by decide +kernel)

private def box30243_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram37_right.bind (run row30243Orientation.signs 32 0x76a4748376538491a68165316431613064baa6b9b4a9a9b696737653914360529781a681938165315031a9706130a08697858175a174608386737063765384537453715361539543914390435043a681768193816081a04190418631953165315431803140316130))).map Grid.toRows)
private def box30243_13_gram39_run0 : Option (Grid 12) := box30243_13_gram39_run0Rows.map Grid.ofRows
private theorem box30243_13_gram39_run0_eq : (box30243_13_gram37_right.bind (run row30243Orientation.signs 32 0x76a4748376538491a68165316431613064baa6b9b4a9a9b696737653914360529781a681938165315031a9706130a08697858175a174608386737063765384537453715361539543914390435043a681768193816081a04190418631953165315431803140316130)) = box30243_13_gram39_run0 := by decide +kernel

private def box30243_13_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram39_run0.bind (run row30243Orientation.signs 20 0x76a4748376538491a68165316431613064baa6b9b4a9a9b696737653914360529781a68193816531))).map Grid.toRows)
private def box30243_13_gram39_run32 : Option (Grid 12) := box30243_13_gram39_run32Rows.map Grid.ofRows
private theorem box30243_13_gram39_run32_eq : (box30243_13_gram39_run0.bind (run row30243Orientation.signs 20 0x76a4748376538491a68165316431613064baa6b9b4a9a9b696737653914360529781a68193816531)) = box30243_13_gram39_run32 := by decide +kernel

private theorem box30243_13_gram39_run : box30243_13_gram37_right.bind (run row30243Orientation.signs 52 0x76a4748376538491a68165316431613064baa6b9b4a9a9b696737653914360529781a681938165315031a9706130a08697858175a174608386737063765384537453715361539543914390435043a681768193816081a04190418631953165315431803140316130) = box30243_13_gram39_run32 :=
  run_from_eq row30243Orientation.signs 32 20 0x76a4748376538491a68165316431613064baa6b9b4a9a9b696737653914360529781a681938165315031a9706130a08697858175a174608386737063765384537453715361539543914390435043a681768193816081a04190418631953165315431803140316130 box30243_13_gram39_run0_eq (box30243_13_gram39_run32_eq)

def box30243_13_gram39 : Tree 12 := .close 52 0x76a4748376538491a68165316431613064baa6b9b4a9a9b696737653914360529781a681938165315031a9706130a08697858175a174608386737063765384537453715361539543914390435043a681768193816081a04190418631953165315431803140316130
private theorem box30243_13_gram39_checked : box30243_13_gram39.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram37_right = true :=
  Tree.checkToFrom_close_eq box30243_13_gram39_run (by decide +kernel)

def box30243_13_gram37 : Tree 12 := .split 9 0x938191439381a17474536053914350434031 1 3 (41692908611199) box30243_13_gram38 box30243_13_gram39
private theorem box30243_13_gram37_checked : box30243_13_gram37.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram36_left = true :=
  Tree.checkToFrom_split_eq box30243_13_gram37_run box30243_13_gram37_left_eq box30243_13_gram37_right_eq box30243_13_gram38_checked box30243_13_gram39_checked

private def box30243_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram36_right.bind (run row30243Orientation.signs 32 0xa3b5b365a574a354a5b3b5a3549395837483b563845374538491b391a3819381b3619341b53165315431613061b9b196b1868175b1a4b394a394b1943194a5747483608396738673765384537453715361539143b8918491a98193819341653154316130b4a88175b1a43194a174978384537453715391437681938160819341543180316130b4a881753194845371536053914393819341b89431949143504384919381934154314031))).map Grid.toRows)
private def box30243_13_gram40_run0 : Option (Grid 12) := box30243_13_gram40_run0Rows.map Grid.ofRows
private theorem box30243_13_gram40_run0_eq : (box30243_13_gram36_right.bind (run row30243Orientation.signs 32 0xa3b5b365a574a354a5b3b5a3549395837483b563845374538491b391a3819381b3619341b53165315431613061b9b196b1868175b1a4b394a394b1943194a5747483608396738673765384537453715361539143b8918491a98193819341653154316130b4a88175b1a43194a174978384537453715391437681938160819341543180316130b4a881753194845371536053914393819341b89431949143504384919381934154314031)) = box30243_13_gram40_run0 := by decide +kernel

private def box30243_13_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram40_run0.bind (run row30243Orientation.signs 32 0xa3b5b365a574a354a5b3b5a3549395837483b563845374538491b391a3819381b3619341b53165315431613061b9b196b1868175b1a4b394a394b1943194a5747483608396738673765384537453715361539143b8918491a98193819341653154316130b4a88175b1a4))).map Grid.toRows)
private def box30243_13_gram40_run32 : Option (Grid 12) := box30243_13_gram40_run32Rows.map Grid.ofRows
private theorem box30243_13_gram40_run32_eq : (box30243_13_gram40_run0.bind (run row30243Orientation.signs 32 0xa3b5b365a574a354a5b3b5a3549395837483b563845374538491b391a3819381b3619341b53165315431613061b9b196b1868175b1a4b394a394b1943194a5747483608396738673765384537453715361539143b8918491a98193819341653154316130b4a88175b1a4)) = box30243_13_gram40_run32 := by decide +kernel

private def box30243_13_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram40_run32.bind (run row30243Orientation.signs 21 0xa3b5b365a574a354a5b3b5a3549395837483b563845374538491b391a3819381b3619341b53165315431))).map Grid.toRows)
private def box30243_13_gram40_run64 : Option (Grid 12) := box30243_13_gram40_run64Rows.map Grid.ofRows
private theorem box30243_13_gram40_run64_eq : (box30243_13_gram40_run32.bind (run row30243Orientation.signs 21 0xa3b5b365a574a354a5b3b5a3549395837483b563845374538491b391a3819381b3619341b53165315431)) = box30243_13_gram40_run64 := by decide +kernel

private theorem box30243_13_gram40_run : box30243_13_gram36_right.bind (run row30243Orientation.signs 85 0xa3b5b365a574a354a5b3b5a3549395837483b563845374538491b391a3819381b3619341b53165315431613061b9b196b1868175b1a4b394a394b1943194a5747483608396738673765384537453715361539143b8918491a98193819341653154316130b4a88175b1a43194a174978384537453715391437681938160819341543180316130b4a881753194845371536053914393819341b89431949143504384919381934154314031) = box30243_13_gram40_run64 :=
  run_from_eq row30243Orientation.signs 32 53 0xa3b5b365a574a354a5b3b5a3549395837483b563845374538491b391a3819381b3619341b53165315431613061b9b196b1868175b1a4b394a394b1943194a5747483608396738673765384537453715361539143b8918491a98193819341653154316130b4a88175b1a43194a174978384537453715391437681938160819341543180316130b4a881753194845371536053914393819341b89431949143504384919381934154314031 box30243_13_gram40_run0_eq (run_from_eq row30243Orientation.signs 32 21 0xa3b5b365a574a354a5b3b5a3549395837483b563845374538491b391a3819381b3619341b53165315431613061b9b196b1868175b1a4b394a394b1943194a5747483608396738673765384537453715361539143b8918491a98193819341653154316130b4a88175b1a4 box30243_13_gram40_run32_eq (box30243_13_gram40_run64_eq))

def box30243_13_gram40 : Tree 12 := .close 85 0xa3b5b365a574a354a5b3b5a3549395837483b563845374538491b391a3819381b3619341b53165315431613061b9b196b1868175b1a4b394a394b1943194a5747483608396738673765384537453715361539143b8918491a98193819341653154316130b4a88175b1a43194a174978384537453715391437681938160819341543180316130b4a881753194845371536053914393819341b89431949143504384919381934154314031
private theorem box30243_13_gram40_checked : box30243_13_gram40.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box30243_13_gram40_run (by decide +kernel)

def box30243_13_gram36 : Tree 12 := .split 18 0x914393819143938191439381914393819143938191439381b4a881759184845371535431 3 4 (88286349848201) box30243_13_gram37 box30243_13_gram40
private theorem box30243_13_gram36_checked : box30243_13_gram36.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram35_left = true :=
  Tree.checkToFrom_split_eq box30243_13_gram36_run box30243_13_gram36_left_eq box30243_13_gram36_right_eq box30243_13_gram37_checked box30243_13_gram40_checked

private def box30243_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram35_right.bind (run row30243Orientation.signs 32 0x9143938191439381914393819143938191439381914393819143938190819143a6819381a186a0868175867380737163706376539143a68176819381a0816051653180315031613081759184a17484537453645371536153605350436531543140316130))).map Grid.toRows)
private def box30243_13_gram41_run0 : Option (Grid 12) := box30243_13_gram41_run0Rows.map Grid.ofRows
private theorem box30243_13_gram41_run0_eq : (box30243_13_gram35_right.bind (run row30243Orientation.signs 32 0x9143938191439381914393819143938191439381914393819143938190819143a6819381a186a0868175867380737163706376539143a68176819381a0816051653180315031613081759184a17484537453645371536153605350436531543140316130)) = box30243_13_gram41_run0 := by decide +kernel

private def box30243_13_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram41_run0.bind (run row30243Orientation.signs 18 0x9143938191439381914393819143938191439381914393819143938190819143a6819381))).map Grid.toRows)
private def box30243_13_gram41_run32 : Option (Grid 12) := box30243_13_gram41_run32Rows.map Grid.ofRows
private theorem box30243_13_gram41_run32_eq : (box30243_13_gram41_run0.bind (run row30243Orientation.signs 18 0x9143938191439381914393819143938191439381914393819143938190819143a6819381)) = box30243_13_gram41_run32 := by decide +kernel

private theorem box30243_13_gram41_run : box30243_13_gram35_right.bind (run row30243Orientation.signs 50 0x9143938191439381914393819143938191439381914393819143938190819143a6819381a186a0868175867380737163706376539143a68176819381a0816051653180315031613081759184a17484537453645371536153605350436531543140316130) = box30243_13_gram41_run32 :=
  run_from_eq row30243Orientation.signs 32 18 0x9143938191439381914393819143938191439381914393819143938190819143a6819381a186a0868175867380737163706376539143a68176819381a0816051653180315031613081759184a17484537453645371536153605350436531543140316130 box30243_13_gram41_run0_eq (box30243_13_gram41_run32_eq)

private def box30243_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram41_run32 0 0 3 4 (88286349848201) false).map Grid.toRows)
private def box30243_13_gram41_left : Option (Grid 12) := box30243_13_gram41_leftRows.map Grid.ofRows
private theorem box30243_13_gram41_left_eq : splitChild? row30243Orientation.signs box30243_13_gram41_run32 0 0 3 4 (88286349848201) false = box30243_13_gram41_left := by decide +kernel

private def box30243_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram41_run32 0 0 3 4 (88286349848201) true).map Grid.toRows)
private def box30243_13_gram41_right : Option (Grid 12) := box30243_13_gram41_rightRows.map Grid.ofRows
private theorem box30243_13_gram41_right_eq : splitChild? row30243Orientation.signs box30243_13_gram41_run32 0 0 3 4 (88286349848201) true = box30243_13_gram41_right := by decide +kernel

private def box30243_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram41_left.bind (run row30243Orientation.signs 32 0x76a47453a6815461a87064baa6b9a9b6a186a0866043a6819681a97096ba64baa6b9b4a9a9b6a186a0869143a68196819381a970a6b9a9b6a186a08696739143904396819381a970a6b9a9b696739143904396819381a970914390439381a04164314031))).map Grid.toRows)
private def box30243_13_gram42_run0 : Option (Grid 12) := box30243_13_gram42_run0Rows.map Grid.ofRows
private theorem box30243_13_gram42_run0_eq : (box30243_13_gram41_left.bind (run row30243Orientation.signs 32 0x76a47453a6815461a87064baa6b9a9b6a186a0866043a6819681a97096ba64baa6b9b4a9a9b6a186a0869143a68196819381a970a6b9a9b6a186a08696739143904396819381a970a6b9a9b696739143904396819381a970914390439381a04164314031)) = box30243_13_gram42_run0 := by decide +kernel

private def box30243_13_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram42_run0.bind (run row30243Orientation.signs 18 0x76a47453a6815461a87064baa6b9a9b6a186a0866043a6819681a97096ba64baa6b9b4a9))).map Grid.toRows)
private def box30243_13_gram42_run32 : Option (Grid 12) := box30243_13_gram42_run32Rows.map Grid.ofRows
private theorem box30243_13_gram42_run32_eq : (box30243_13_gram42_run0.bind (run row30243Orientation.signs 18 0x76a47453a6815461a87064baa6b9a9b6a186a0866043a6819681a97096ba64baa6b9b4a9)) = box30243_13_gram42_run32 := by decide +kernel

private theorem box30243_13_gram42_run : box30243_13_gram41_left.bind (run row30243Orientation.signs 50 0x76a47453a6815461a87064baa6b9a9b6a186a0866043a6819681a97096ba64baa6b9b4a9a9b6a186a0869143a68196819381a970a6b9a9b6a186a08696739143904396819381a970a6b9a9b696739143904396819381a970914390439381a04164314031) = box30243_13_gram42_run32 :=
  run_from_eq row30243Orientation.signs 32 18 0x76a47453a6815461a87064baa6b9a9b6a186a0866043a6819681a97096ba64baa6b9b4a9a9b6a186a0869143a68196819381a970a6b9a9b6a186a08696739143904396819381a970a6b9a9b696739143904396819381a970914390439381a04164314031 box30243_13_gram42_run0_eq (box30243_13_gram42_run32_eq)

def box30243_13_gram42 : Tree 12 := .close 50 0x76a47453a6815461a87064baa6b9a9b6a186a0866043a6819681a97096ba64baa6b9b4a9a9b6a186a0869143a68196819381a970a6b9a9b6a186a08696739143904396819381a970a6b9a9b696739143904396819381a970914390439381a04164314031
private theorem box30243_13_gram42_checked : box30243_13_gram42.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram41_left = true :=
  Tree.checkToFrom_close_eq box30243_13_gram42_run (by decide +kernel)

private def box30243_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram41_right.bind (run row30243Orientation.signs 30 0xa087a8b6b89696baa6b9a9b69681a97096baa6b9a9b6a0869143978196819381a970a6b9a9b696739143904396819381a970914390439381a0414031))).map Grid.toRows)
private def box30243_13_gram43_run0 : Option (Grid 12) := box30243_13_gram43_run0Rows.map Grid.ofRows
private theorem box30243_13_gram43_run0_eq : (box30243_13_gram41_right.bind (run row30243Orientation.signs 30 0xa087a8b6b89696baa6b9a9b69681a97096baa6b9a9b6a0869143978196819381a970a6b9a9b696739143904396819381a970914390439381a0414031)) = box30243_13_gram43_run0 := by decide +kernel

private theorem box30243_13_gram43_run : box30243_13_gram41_right.bind (run row30243Orientation.signs 30 0xa087a8b6b89696baa6b9a9b69681a97096baa6b9a9b6a0869143978196819381a970a6b9a9b696739143904396819381a970914390439381a0414031) = box30243_13_gram43_run0 :=
  box30243_13_gram43_run0_eq

def box30243_13_gram43 : Tree 12 := .close 30 0xa087a8b6b89696baa6b9a9b69681a97096baa6b9a9b6a0869143978196819381a970a6b9a9b696739143904396819381a970914390439381a0414031
private theorem box30243_13_gram43_checked : box30243_13_gram43.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram41_right = true :=
  Tree.checkToFrom_close_eq box30243_13_gram43_run (by decide +kernel)

def box30243_13_gram41 : Tree 12 := .split 50 0x9143938191439381914393819143938191439381914393819143938190819143a6819381a186a0868175867380737163706376539143a68176819381a0816051653180315031613081759184a17484537453645371536153605350436531543140316130 3 4 (88286349848201) box30243_13_gram42 box30243_13_gram43
private theorem box30243_13_gram41_checked : box30243_13_gram41.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram35_right = true :=
  Tree.checkToFrom_split_eq box30243_13_gram41_run box30243_13_gram41_left_eq box30243_13_gram41_right_eq box30243_13_gram42_checked box30243_13_gram43_checked

def box30243_13_gram35 : Tree 12 := .split 2 0x54836430 1 3 (55703525120070) box30243_13_gram36 box30243_13_gram41
private theorem box30243_13_gram35_checked : box30243_13_gram35.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram34_left = true :=
  Tree.checkToFrom_split_eq box30243_13_gram35_run box30243_13_gram35_left_eq box30243_13_gram35_right_eq box30243_13_gram36_checked box30243_13_gram41_checked

private def box30243_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram34_right.bind (run row30243Orientation.signs 1 0x6453))).map Grid.toRows)
private def box30243_13_gram44_run0 : Option (Grid 12) := box30243_13_gram44_run0Rows.map Grid.ofRows
private theorem box30243_13_gram44_run0_eq : (box30243_13_gram34_right.bind (run row30243Orientation.signs 1 0x6453)) = box30243_13_gram44_run0 := by decide +kernel

private theorem box30243_13_gram44_run : box30243_13_gram34_right.bind (run row30243Orientation.signs 1 0x6453) = box30243_13_gram44_run0 :=
  box30243_13_gram44_run0_eq

private def box30243_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram44_run0 0 0 1 3 (55703525120070) false).map Grid.toRows)
private def box30243_13_gram44_left : Option (Grid 12) := box30243_13_gram44_leftRows.map Grid.ofRows
private theorem box30243_13_gram44_left_eq : splitChild? row30243Orientation.signs box30243_13_gram44_run0 0 0 1 3 (55703525120070) false = box30243_13_gram44_left := by decide +kernel

private def box30243_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram44_run0 0 0 1 3 (55703525120070) true).map Grid.toRows)
private def box30243_13_gram44_right : Option (Grid 12) := box30243_13_gram44_rightRows.map Grid.ofRows
private theorem box30243_13_gram44_right_eq : splitChild? row30243Orientation.signs box30243_13_gram44_run0 0 0 1 3 (55703525120070) true = box30243_13_gram44_right := by decide +kernel

private def box30243_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram44_left.bind (run row30243Orientation.signs 22 0x3194918393418175319471539143938131949143938193419174745391439381543181759184548371538431))).map Grid.toRows)
private def box30243_13_gram45_run0 : Option (Grid 12) := box30243_13_gram45_run0Rows.map Grid.ofRows
private theorem box30243_13_gram45_run0_eq : (box30243_13_gram44_left.bind (run row30243Orientation.signs 22 0x3194918393418175319471539143938131949143938193419174745391439381543181759184548371538431)) = box30243_13_gram45_run0 := by decide +kernel

private theorem box30243_13_gram45_run : box30243_13_gram44_left.bind (run row30243Orientation.signs 22 0x3194918393418175319471539143938131949143938193419174745391439381543181759184548371538431) = box30243_13_gram45_run0 :=
  box30243_13_gram45_run0_eq

def box30243_13_gram45 : Tree 12 := .close 22 0x3194918393418175319471539143938131949143938193419174745391439381543181759184548371538431
private theorem box30243_13_gram45_checked : box30243_13_gram45.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram44_left = true :=
  Tree.checkToFrom_close_eq box30243_13_gram45_run (by decide +kernel)

private def box30243_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram44_right.bind (run row30243Orientation.signs 30 0x8491a681938190816031a186817591748673807371637063765374537681546160416531643164306130918460838653715361536531803140316130))).map Grid.toRows)
private def box30243_13_gram46_run0 : Option (Grid 12) := box30243_13_gram46_run0Rows.map Grid.ofRows
private theorem box30243_13_gram46_run0_eq : (box30243_13_gram44_right.bind (run row30243Orientation.signs 30 0x8491a681938190816031a186817591748673807371637063765374537681546160416531643164306130918460838653715361536531803140316130)) = box30243_13_gram46_run0 := by decide +kernel

private theorem box30243_13_gram46_run : box30243_13_gram44_right.bind (run row30243Orientation.signs 30 0x8491a681938190816031a186817591748673807371637063765374537681546160416531643164306130918460838653715361536531803140316130) = box30243_13_gram46_run0 :=
  box30243_13_gram46_run0_eq

private def box30243_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram46_run0 0 0 3 4 (122764531558879) false).map Grid.toRows)
private def box30243_13_gram46_left : Option (Grid 12) := box30243_13_gram46_leftRows.map Grid.ofRows
private theorem box30243_13_gram46_left_eq : splitChild? row30243Orientation.signs box30243_13_gram46_run0 0 0 3 4 (122764531558879) false = box30243_13_gram46_left := by decide +kernel

private def box30243_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram46_run0 0 0 3 4 (122764531558879) true).map Grid.toRows)
private def box30243_13_gram46_right : Option (Grid 12) := box30243_13_gram46_rightRows.map Grid.ofRows
private theorem box30243_13_gram46_right_eq : splitChild? row30243Orientation.signs box30243_13_gram46_run0 0 0 3 4 (122764531558879) true = box30243_13_gram46_right := by decide +kernel

private def box30243_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram46_left.bind (run row30243Orientation.signs 32 0xa8b6b89696b1a6819681a87091b6b196b186a186a086b1a4804384919681a04196baa6b9b4a9a9b6a1864086967391438043849196819341a970a6b9a9b6b89693849673914390438491978196819341a970a6b9a9b6a08693849673914390438043849196819341a970a086938490748453745391438043a0414031))).map Grid.toRows)
private def box30243_13_gram47_run0 : Option (Grid 12) := box30243_13_gram47_run0Rows.map Grid.ofRows
private theorem box30243_13_gram47_run0_eq : (box30243_13_gram46_left.bind (run row30243Orientation.signs 32 0xa8b6b89696b1a6819681a87091b6b196b186a186a086b1a4804384919681a04196baa6b9b4a9a9b6a1864086967391438043849196819341a970a6b9a9b6b89693849673914390438491978196819341a970a6b9a9b6a08693849673914390438043849196819341a970a086938490748453745391438043a0414031)) = box30243_13_gram47_run0 := by decide +kernel

private def box30243_13_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram47_run0.bind (run row30243Orientation.signs 30 0xa8b6b89696b1a6819681a87091b6b196b186a186a086b1a4804384919681a04196baa6b9b4a9a9b6a1864086967391438043849196819341a970a6b9))).map Grid.toRows)
private def box30243_13_gram47_run32 : Option (Grid 12) := box30243_13_gram47_run32Rows.map Grid.ofRows
private theorem box30243_13_gram47_run32_eq : (box30243_13_gram47_run0.bind (run row30243Orientation.signs 30 0xa8b6b89696b1a6819681a87091b6b196b186a186a086b1a4804384919681a04196baa6b9b4a9a9b6a1864086967391438043849196819341a970a6b9)) = box30243_13_gram47_run32 := by decide +kernel

private theorem box30243_13_gram47_run : box30243_13_gram46_left.bind (run row30243Orientation.signs 62 0xa8b6b89696b1a6819681a87091b6b196b186a186a086b1a4804384919681a04196baa6b9b4a9a9b6a1864086967391438043849196819341a970a6b9a9b6b89693849673914390438491978196819341a970a6b9a9b6a08693849673914390438043849196819341a970a086938490748453745391438043a0414031) = box30243_13_gram47_run32 :=
  run_from_eq row30243Orientation.signs 32 30 0xa8b6b89696b1a6819681a87091b6b196b186a186a086b1a4804384919681a04196baa6b9b4a9a9b6a1864086967391438043849196819341a970a6b9a9b6b89693849673914390438491978196819341a970a6b9a9b6a08693849673914390438043849196819341a970a086938490748453745391438043a0414031 box30243_13_gram47_run0_eq (box30243_13_gram47_run32_eq)

def box30243_13_gram47 : Tree 12 := .close 62 0xa8b6b89696b1a6819681a87091b6b196b186a186a086b1a4804384919681a04196baa6b9b4a9a9b6a1864086967391438043849196819341a970a6b9a9b6b89693849673914390438491978196819341a970a6b9a9b6a08693849673914390438043849196819341a970a086938490748453745391438043a0414031
private theorem box30243_13_gram47_checked : box30243_13_gram47.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram46_left = true :=
  Tree.checkToFrom_close_eq box30243_13_gram47_run (by decide +kernel)

private def box30243_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram46_right.bind (run row30243Orientation.signs 16 0x6531613031949384845384915461653161308194319493849174845374536453))).map Grid.toRows)
private def box30243_13_gram48_run0 : Option (Grid 12) := box30243_13_gram48_run0Rows.map Grid.ofRows
private theorem box30243_13_gram48_run0_eq : (box30243_13_gram46_right.bind (run row30243Orientation.signs 16 0x6531613031949384845384915461653161308194319493849174845374536453)) = box30243_13_gram48_run0 := by decide +kernel

private theorem box30243_13_gram48_run : box30243_13_gram46_right.bind (run row30243Orientation.signs 16 0x6531613031949384845384915461653161308194319493849174845374536453) = box30243_13_gram48_run0 :=
  box30243_13_gram48_run0_eq

def box30243_13_gram48 : Tree 12 := .close 16 0x6531613031949384845384915461653161308194319493849174845374536453
private theorem box30243_13_gram48_checked : box30243_13_gram48.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram46_right = true :=
  Tree.checkToFrom_close_eq box30243_13_gram48_run (by decide +kernel)

def box30243_13_gram46 : Tree 12 := .split 30 0x8491a681938190816031a186817591748673807371637063765374537681546160416531643164306130918460838653715361536531803140316130 3 4 (122764531558879) box30243_13_gram47 box30243_13_gram48
private theorem box30243_13_gram46_checked : box30243_13_gram46.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram44_right = true :=
  Tree.checkToFrom_split_eq box30243_13_gram46_run box30243_13_gram46_left_eq box30243_13_gram46_right_eq box30243_13_gram47_checked box30243_13_gram48_checked

def box30243_13_gram44 : Tree 12 := .split 1 0x6453 1 3 (55703525120070) box30243_13_gram45 box30243_13_gram46
private theorem box30243_13_gram44_checked : box30243_13_gram44.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram34_right = true :=
  Tree.checkToFrom_split_eq box30243_13_gram44_run box30243_13_gram44_left_eq box30243_13_gram44_right_eq box30243_13_gram45_checked box30243_13_gram46_checked

def box30243_13_gram34 : Tree 12 := .split 1 0x7183 3 4 (105525440703540) box30243_13_gram35 box30243_13_gram44
private theorem box30243_13_gram34_checked : box30243_13_gram34.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram33_left = true :=
  Tree.checkToFrom_split_eq box30243_13_gram34_run box30243_13_gram34_left_eq box30243_13_gram34_right_eq box30243_13_gram35_checked box30243_13_gram44_checked

private def box30243_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram33_right.bind (run row30243Orientation.signs 12 0x312032103287218771867285826571638653615365316130))).map Grid.toRows)
private def box30243_13_gram49_run0 : Option (Grid 12) := box30243_13_gram49_run0Rows.map Grid.ofRows
private theorem box30243_13_gram49_run0_eq : (box30243_13_gram33_right.bind (run row30243Orientation.signs 12 0x312032103287218771867285826571638653615365316130)) = box30243_13_gram49_run0 := by decide +kernel

private theorem box30243_13_gram49_run : box30243_13_gram33_right.bind (run row30243Orientation.signs 12 0x312032103287218771867285826571638653615365316130) = box30243_13_gram49_run0 :=
  box30243_13_gram49_run0_eq

def box30243_13_gram49 : Tree 12 := .close 12 0x312032103287218771867285826571638653615365316130
private theorem box30243_13_gram49_checked : box30243_13_gram49.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram33_right = true :=
  Tree.checkToFrom_close_eq box30243_13_gram49_run (by decide +kernel)

def box30243_13_gram33 : Tree 12 := .split 0 0x0 1 3 (83724758137813) box30243_13_gram34 box30243_13_gram49
private theorem box30243_13_gram33_checked : box30243_13_gram33.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram32_left = true :=
  Tree.checkToFrom_split_eq box30243_13_gram33_run box30243_13_gram33_left_eq box30243_13_gram33_right_eq box30243_13_gram34_checked box30243_13_gram49_checked

private theorem box30243_13_gram50_run : box30243_13_gram32_right.bind (run row30243Orientation.signs 0 0x0) = box30243_13_gram32_right :=
  run_from_zero row30243Orientation.signs 0 box30243_13_gram32_right

private def box30243_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram32_right 0 0 1 3 (83724758137813) false).map Grid.toRows)
private def box30243_13_gram50_left : Option (Grid 12) := box30243_13_gram50_leftRows.map Grid.ofRows
private theorem box30243_13_gram50_left_eq : splitChild? row30243Orientation.signs box30243_13_gram32_right 0 0 1 3 (83724758137813) false = box30243_13_gram50_left := by decide +kernel

private def box30243_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram32_right 0 0 1 3 (83724758137813) true).map Grid.toRows)
private def box30243_13_gram50_right : Option (Grid 12) := box30243_13_gram50_rightRows.map Grid.ofRows
private theorem box30243_13_gram50_right_eq : splitChild? row30243Orientation.signs box30243_13_gram32_right 0 0 1 3 (83724758137813) true = box30243_13_gram50_right := by decide +kernel

private def box30243_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram50_left.bind (run row30243Orientation.signs 4 0x7183815371534031))).map Grid.toRows)
private def box30243_13_gram51_run0 : Option (Grid 12) := box30243_13_gram51_run0Rows.map Grid.ofRows
private theorem box30243_13_gram51_run0_eq : (box30243_13_gram50_left.bind (run row30243Orientation.signs 4 0x7183815371534031)) = box30243_13_gram51_run0 := by decide +kernel

private theorem box30243_13_gram51_run : box30243_13_gram50_left.bind (run row30243Orientation.signs 4 0x7183815371534031) = box30243_13_gram51_run0 :=
  box30243_13_gram51_run0_eq

private def box30243_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram51_run0 0 0 3 4 (174481804124895) false).map Grid.toRows)
private def box30243_13_gram51_left : Option (Grid 12) := box30243_13_gram51_leftRows.map Grid.ofRows
private theorem box30243_13_gram51_left_eq : splitChild? row30243Orientation.signs box30243_13_gram51_run0 0 0 3 4 (174481804124895) false = box30243_13_gram51_left := by decide +kernel

private def box30243_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram51_run0 0 0 3 4 (174481804124895) true).map Grid.toRows)
private def box30243_13_gram51_right : Option (Grid 12) := box30243_13_gram51_rightRows.map Grid.ofRows
private theorem box30243_13_gram51_right_eq : splitChild? row30243Orientation.signs box30243_13_gram51_run0 0 0 3 4 (174481804124895) true = box30243_13_gram51_right := by decide +kernel

private def box30243_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram51_left.bind (run row30243Orientation.signs 7 0x6053508764538043918484735473))).map Grid.toRows)
private def box30243_13_gram52_run0 : Option (Grid 12) := box30243_13_gram52_run0Rows.map Grid.ofRows
private theorem box30243_13_gram52_run0_eq : (box30243_13_gram51_left.bind (run row30243Orientation.signs 7 0x6053508764538043918484735473)) = box30243_13_gram52_run0 := by decide +kernel

private theorem box30243_13_gram52_run : box30243_13_gram51_left.bind (run row30243Orientation.signs 7 0x6053508764538043918484735473) = box30243_13_gram52_run0 :=
  box30243_13_gram52_run0_eq

private def box30243_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram52_run0 0 0 1 3 (55703525120070) false).map Grid.toRows)
private def box30243_13_gram52_left : Option (Grid 12) := box30243_13_gram52_leftRows.map Grid.ofRows
private theorem box30243_13_gram52_left_eq : splitChild? row30243Orientation.signs box30243_13_gram52_run0 0 0 1 3 (55703525120070) false = box30243_13_gram52_left := by decide +kernel

private def box30243_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_13_gram52_run0 0 0 1 3 (55703525120070) true).map Grid.toRows)
private def box30243_13_gram52_right : Option (Grid 12) := box30243_13_gram52_rightRows.map Grid.ofRows
private theorem box30243_13_gram52_right_eq : splitChild? row30243Orientation.signs box30243_13_gram52_run0 0 0 1 3 (55703525120070) true = box30243_13_gram52_right := by decide +kernel

private def box30243_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram52_left.bind (run row30243Orientation.signs 6 0x315454735471745174837153))).map Grid.toRows)
private def box30243_13_gram53_run0 : Option (Grid 12) := box30243_13_gram53_run0Rows.map Grid.ofRows
private theorem box30243_13_gram53_run0_eq : (box30243_13_gram52_left.bind (run row30243Orientation.signs 6 0x315454735471745174837153)) = box30243_13_gram53_run0 := by decide +kernel

private theorem box30243_13_gram53_run : box30243_13_gram52_left.bind (run row30243Orientation.signs 6 0x315454735471745174837153) = box30243_13_gram53_run0 :=
  box30243_13_gram53_run0_eq

def box30243_13_gram53 : Tree 12 := .close 6 0x315454735471745174837153
private theorem box30243_13_gram53_checked : box30243_13_gram53.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram52_left = true :=
  Tree.checkToFrom_close_eq box30243_13_gram53_run (by decide +kernel)

private def box30243_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram52_right.bind (run row30243Orientation.signs 23 0x31949354958393815461934165316431613064978175917474836083716376537153615376816531843180316130))).map Grid.toRows)
private def box30243_13_gram54_run0 : Option (Grid 12) := box30243_13_gram54_run0Rows.map Grid.ofRows
private theorem box30243_13_gram54_run0_eq : (box30243_13_gram52_right.bind (run row30243Orientation.signs 23 0x31949354958393815461934165316431613064978175917474836083716376537153615376816531843180316130)) = box30243_13_gram54_run0 := by decide +kernel

private theorem box30243_13_gram54_run : box30243_13_gram52_right.bind (run row30243Orientation.signs 23 0x31949354958393815461934165316431613064978175917474836083716376537153615376816531843180316130) = box30243_13_gram54_run0 :=
  box30243_13_gram54_run0_eq

def box30243_13_gram54 : Tree 12 := .close 23 0x31949354958393815461934165316431613064978175917474836083716376537153615376816531843180316130
private theorem box30243_13_gram54_checked : box30243_13_gram54.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram52_right = true :=
  Tree.checkToFrom_close_eq box30243_13_gram54_run (by decide +kernel)

def box30243_13_gram52 : Tree 12 := .split 7 0x6053508764538043918484735473 1 3 (55703525120070) box30243_13_gram53 box30243_13_gram54
private theorem box30243_13_gram52_checked : box30243_13_gram52.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram51_left = true :=
  Tree.checkToFrom_split_eq box30243_13_gram52_run box30243_13_gram52_left_eq box30243_13_gram52_right_eq box30243_13_gram53_checked box30243_13_gram54_checked

private def box30243_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram51_right.bind (run row30243Orientation.signs 1 0x7043))).map Grid.toRows)
private def box30243_13_gram55_run0 : Option (Grid 12) := box30243_13_gram55_run0Rows.map Grid.ofRows
private theorem box30243_13_gram55_run0_eq : (box30243_13_gram51_right.bind (run row30243Orientation.signs 1 0x7043)) = box30243_13_gram55_run0 := by decide +kernel

private theorem box30243_13_gram55_run : box30243_13_gram51_right.bind (run row30243Orientation.signs 1 0x7043) = box30243_13_gram55_run0 :=
  box30243_13_gram55_run0_eq

def box30243_13_gram55 : Tree 12 := .close 1 0x7043
private theorem box30243_13_gram55_checked : box30243_13_gram55.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram51_right = true :=
  Tree.checkToFrom_close_eq box30243_13_gram55_run (by decide +kernel)

def box30243_13_gram51 : Tree 12 := .split 4 0x7183815371534031 3 4 (174481804124895) box30243_13_gram52 box30243_13_gram55
private theorem box30243_13_gram51_checked : box30243_13_gram51.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram50_left = true :=
  Tree.checkToFrom_split_eq box30243_13_gram51_run box30243_13_gram51_left_eq box30243_13_gram51_right_eq box30243_13_gram52_checked box30243_13_gram55_checked

private def box30243_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_13_gram50_right.bind (run row30243Orientation.signs 12 0x312032103287218771867285826571638653615365316130))).map Grid.toRows)
private def box30243_13_gram56_run0 : Option (Grid 12) := box30243_13_gram56_run0Rows.map Grid.ofRows
private theorem box30243_13_gram56_run0_eq : (box30243_13_gram50_right.bind (run row30243Orientation.signs 12 0x312032103287218771867285826571638653615365316130)) = box30243_13_gram56_run0 := by decide +kernel

private theorem box30243_13_gram56_run : box30243_13_gram50_right.bind (run row30243Orientation.signs 12 0x312032103287218771867285826571638653615365316130) = box30243_13_gram56_run0 :=
  box30243_13_gram56_run0_eq

def box30243_13_gram56 : Tree 12 := .close 12 0x312032103287218771867285826571638653615365316130
private theorem box30243_13_gram56_checked : box30243_13_gram56.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram50_right = true :=
  Tree.checkToFrom_close_eq box30243_13_gram56_run (by decide +kernel)

def box30243_13_gram50 : Tree 12 := .split 0 0x0 1 3 (83724758137813) box30243_13_gram51 box30243_13_gram56
private theorem box30243_13_gram50_checked : box30243_13_gram50.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram32_right = true :=
  Tree.checkToFrom_split_eq box30243_13_gram50_run box30243_13_gram50_left_eq box30243_13_gram50_right_eq box30243_13_gram51_checked box30243_13_gram56_checked

def box30243_13_gram32 : Tree 12 := .split 0 0x0 3 4 (140003622414218) box30243_13_gram33 box30243_13_gram50
theorem box30243_13_gram32_checked : box30243_13_gram32.checkToFrom row30243Orientation.signs (fun _ => false) box30243_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box30243_13_gram32_run box30243_13_gram32_left_eq box30243_13_gram32_right_eq box30243_13_gram33_checked box30243_13_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
