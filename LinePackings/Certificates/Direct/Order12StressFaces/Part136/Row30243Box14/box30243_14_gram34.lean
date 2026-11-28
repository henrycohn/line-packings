module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box14.Bounds

/-! # Gram checks for row 30243 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30243_14_gram34_run : box30243_14_gram0_right.bind (run row30243Orientation.signs 0 0x0) = box30243_14_gram0_right :=
  run_from_zero row30243Orientation.signs 0 box30243_14_gram0_right

private def box30243_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram0_right 0 0 3 4 (141226945713246) false).map Grid.toRows)
private def box30243_14_gram34_left : Option (Grid 12) := box30243_14_gram34_leftRows.map Grid.ofRows
private theorem box30243_14_gram34_left_eq : splitChild? row30243Orientation.signs box30243_14_gram0_right 0 0 3 4 (141226945713246) false = box30243_14_gram34_left := by decide +kernel

private def box30243_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram0_right 0 0 3 4 (141226945713246) true).map Grid.toRows)
private def box30243_14_gram34_right : Option (Grid 12) := box30243_14_gram34_rightRows.map Grid.ofRows
private theorem box30243_14_gram34_right_eq : splitChild? row30243Orientation.signs box30243_14_gram0_right 0 0 3 4 (141226945713246) true = box30243_14_gram34_right := by decide +kernel

private theorem box30243_14_gram35_run : box30243_14_gram34_left.bind (run row30243Orientation.signs 0 0x0) = box30243_14_gram34_left :=
  run_from_zero row30243Orientation.signs 0 box30243_14_gram34_left

private def box30243_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram34_left 0 0 1 3 (84152602088570) false).map Grid.toRows)
private def box30243_14_gram35_left : Option (Grid 12) := box30243_14_gram35_leftRows.map Grid.ofRows
private theorem box30243_14_gram35_left_eq : splitChild? row30243Orientation.signs box30243_14_gram34_left 0 0 1 3 (84152602088570) false = box30243_14_gram35_left := by decide +kernel

private def box30243_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram34_left 0 0 1 3 (84152602088570) true).map Grid.toRows)
private def box30243_14_gram35_right : Option (Grid 12) := box30243_14_gram35_rightRows.map Grid.ofRows
private theorem box30243_14_gram35_right_eq : splitChild? row30243Orientation.signs box30243_14_gram34_left 0 0 1 3 (84152602088570) true = box30243_14_gram35_right := by decide +kernel

private def box30243_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram35_left.bind (run row30243Orientation.signs 2 0x71837153))).map Grid.toRows)
private def box30243_14_gram36_run0 : Option (Grid 12) := box30243_14_gram36_run0Rows.map Grid.ofRows
private theorem box30243_14_gram36_run0_eq : (box30243_14_gram35_left.bind (run row30243Orientation.signs 2 0x71837153)) = box30243_14_gram36_run0 := by decide +kernel

private theorem box30243_14_gram36_run : box30243_14_gram35_left.bind (run row30243Orientation.signs 2 0x71837153) = box30243_14_gram36_run0 :=
  box30243_14_gram36_run0_eq

private def box30243_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram36_run0 0 0 3 4 (107175707698616) false).map Grid.toRows)
private def box30243_14_gram36_left : Option (Grid 12) := box30243_14_gram36_leftRows.map Grid.ofRows
private theorem box30243_14_gram36_left_eq : splitChild? row30243Orientation.signs box30243_14_gram36_run0 0 0 3 4 (107175707698616) false = box30243_14_gram36_left := by decide +kernel

private def box30243_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram36_run0 0 0 3 4 (107175707698616) true).map Grid.toRows)
private def box30243_14_gram36_right : Option (Grid 12) := box30243_14_gram36_rightRows.map Grid.ofRows
private theorem box30243_14_gram36_right_eq : splitChild? row30243Orientation.signs box30243_14_gram36_run0 0 0 3 4 (107175707698616) true = box30243_14_gram36_right := by decide +kernel

private def box30243_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram36_left.bind (run row30243Orientation.signs 2 0x54836430))).map Grid.toRows)
private def box30243_14_gram37_run0 : Option (Grid 12) := box30243_14_gram37_run0Rows.map Grid.ofRows
private theorem box30243_14_gram37_run0_eq : (box30243_14_gram36_left.bind (run row30243Orientation.signs 2 0x54836430)) = box30243_14_gram37_run0 := by decide +kernel

private theorem box30243_14_gram37_run : box30243_14_gram36_left.bind (run row30243Orientation.signs 2 0x54836430) = box30243_14_gram37_run0 :=
  box30243_14_gram37_run0_eq

private def box30243_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram37_run0 0 0 1 3 (56465482173640) false).map Grid.toRows)
private def box30243_14_gram37_left : Option (Grid 12) := box30243_14_gram37_leftRows.map Grid.ofRows
private theorem box30243_14_gram37_left_eq : splitChild? row30243Orientation.signs box30243_14_gram37_run0 0 0 1 3 (56465482173640) false = box30243_14_gram37_left := by decide +kernel

private def box30243_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram37_run0 0 0 1 3 (56465482173640) true).map Grid.toRows)
private def box30243_14_gram37_right : Option (Grid 12) := box30243_14_gram37_rightRows.map Grid.ofRows
private theorem box30243_14_gram37_right_eq : splitChild? row30243Orientation.signs box30243_14_gram37_run0 0 0 1 3 (56465482173640) true = box30243_14_gram37_right := by decide +kernel

private def box30243_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram37_left.bind (run row30243Orientation.signs 14 0x914393819143938191439381b1949143938181759184845371535431))).map Grid.toRows)
private def box30243_14_gram38_run0 : Option (Grid 12) := box30243_14_gram38_run0Rows.map Grid.ofRows
private theorem box30243_14_gram38_run0_eq : (box30243_14_gram37_left.bind (run row30243Orientation.signs 14 0x914393819143938191439381b1949143938181759184845371535431)) = box30243_14_gram38_run0 := by decide +kernel

private theorem box30243_14_gram38_run : box30243_14_gram37_left.bind (run row30243Orientation.signs 14 0x914393819143938191439381b1949143938181759184845371535431) = box30243_14_gram38_run0 :=
  box30243_14_gram38_run0_eq

private def box30243_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram38_run0 0 0 3 4 (90150088691301) false).map Grid.toRows)
private def box30243_14_gram38_left : Option (Grid 12) := box30243_14_gram38_leftRows.map Grid.ofRows
private theorem box30243_14_gram38_left_eq : splitChild? row30243Orientation.signs box30243_14_gram38_run0 0 0 3 4 (90150088691301) false = box30243_14_gram38_left := by decide +kernel

private def box30243_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram38_run0 0 0 3 4 (90150088691301) true).map Grid.toRows)
private def box30243_14_gram38_right : Option (Grid 12) := box30243_14_gram38_rightRows.map Grid.ofRows
private theorem box30243_14_gram38_right_eq : splitChild? row30243Orientation.signs box30243_14_gram38_run0 0 0 3 4 (90150088691301) true = box30243_14_gram38_right := by decide +kernel

private def box30243_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram38_left.bind (run row30243Orientation.signs 14 0x9381914393819143938191439381a174745360539143504354314031))).map Grid.toRows)
private def box30243_14_gram39_run0 : Option (Grid 12) := box30243_14_gram39_run0Rows.map Grid.ofRows
private theorem box30243_14_gram39_run0_eq : (box30243_14_gram38_left.bind (run row30243Orientation.signs 14 0x9381914393819143938191439381a174745360539143504354314031)) = box30243_14_gram39_run0 := by decide +kernel

private theorem box30243_14_gram39_run : box30243_14_gram38_left.bind (run row30243Orientation.signs 14 0x9381914393819143938191439381a174745360539143504354314031) = box30243_14_gram39_run0 :=
  box30243_14_gram39_run0_eq

private def box30243_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram39_run0 0 0 1 3 (42621922216175) false).map Grid.toRows)
private def box30243_14_gram39_left : Option (Grid 12) := box30243_14_gram39_leftRows.map Grid.ofRows
private theorem box30243_14_gram39_left_eq : splitChild? row30243Orientation.signs box30243_14_gram39_run0 0 0 1 3 (42621922216175) false = box30243_14_gram39_left := by decide +kernel

private def box30243_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram39_run0 0 0 1 3 (42621922216175) true).map Grid.toRows)
private def box30243_14_gram39_right : Option (Grid 12) := box30243_14_gram39_rightRows.map Grid.ofRows
private theorem box30243_14_gram39_right_eq : splitChild? row30243Orientation.signs box30243_14_gram39_run0 0 0 1 3 (42621922216175) true = box30243_14_gram39_right := by decide +kernel

private def box30243_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram39_left.bind (run row30243Orientation.signs 32 0x9631613096baa6b961b9b1a9a9b6b186a1943194a97497837483a97374539143b8918491a681938193419631863154316130a6b98175b1a4b1943194a984a17497837483a973845374537153615360539143849193819341963154316130b4a850878175a3943194a354709397837153615360539143a98193813194a574a17474839143849193819341817584537453715391439043938193415431903180315031))).map Grid.toRows)
private def box30243_14_gram40_run0 : Option (Grid 12) := box30243_14_gram40_run0Rows.map Grid.ofRows
private theorem box30243_14_gram40_run0_eq : (box30243_14_gram39_left.bind (run row30243Orientation.signs 32 0x9631613096baa6b961b9b1a9a9b6b186a1943194a97497837483a97374539143b8918491a681938193419631863154316130a6b98175b1a4b1943194a984a17497837483a973845374537153615360539143849193819341963154316130b4a850878175a3943194a354709397837153615360539143a98193813194a574a17474839143849193819341817584537453715391439043938193415431903180315031)) = box30243_14_gram40_run0 := by decide +kernel

private def box30243_14_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram40_run0.bind (run row30243Orientation.signs 32 0x9631613096baa6b961b9b1a9a9b6b186a1943194a97497837483a97374539143b8918491a681938193419631863154316130a6b98175b1a4b1943194a984a17497837483a973845374537153615360539143849193819341963154316130b4a85087))).map Grid.toRows)
private def box30243_14_gram40_run32 : Option (Grid 12) := box30243_14_gram40_run32Rows.map Grid.ofRows
private theorem box30243_14_gram40_run32_eq : (box30243_14_gram40_run0.bind (run row30243Orientation.signs 32 0x9631613096baa6b961b9b1a9a9b6b186a1943194a97497837483a97374539143b8918491a681938193419631863154316130a6b98175b1a4b1943194a984a17497837483a973845374537153615360539143849193819341963154316130b4a85087)) = box30243_14_gram40_run32 := by decide +kernel

private def box30243_14_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram40_run32.bind (run row30243Orientation.signs 17 0x9631613096baa6b961b9b1a9a9b6b186a1943194a97497837483a97374539143b891))).map Grid.toRows)
private def box30243_14_gram40_run64 : Option (Grid 12) := box30243_14_gram40_run64Rows.map Grid.ofRows
private theorem box30243_14_gram40_run64_eq : (box30243_14_gram40_run32.bind (run row30243Orientation.signs 17 0x9631613096baa6b961b9b1a9a9b6b186a1943194a97497837483a97374539143b891)) = box30243_14_gram40_run64 := by decide +kernel

private theorem box30243_14_gram40_run : box30243_14_gram39_left.bind (run row30243Orientation.signs 81 0x9631613096baa6b961b9b1a9a9b6b186a1943194a97497837483a97374539143b8918491a681938193419631863154316130a6b98175b1a4b1943194a984a17497837483a973845374537153615360539143849193819341963154316130b4a850878175a3943194a354709397837153615360539143a98193813194a574a17474839143849193819341817584537453715391439043938193415431903180315031) = box30243_14_gram40_run64 :=
  run_from_eq row30243Orientation.signs 32 49 0x9631613096baa6b961b9b1a9a9b6b186a1943194a97497837483a97374539143b8918491a681938193419631863154316130a6b98175b1a4b1943194a984a17497837483a973845374537153615360539143849193819341963154316130b4a850878175a3943194a354709397837153615360539143a98193813194a574a17474839143849193819341817584537453715391439043938193415431903180315031 box30243_14_gram40_run0_eq (run_from_eq row30243Orientation.signs 32 17 0x9631613096baa6b961b9b1a9a9b6b186a1943194a97497837483a97374539143b8918491a681938193419631863154316130a6b98175b1a4b1943194a984a17497837483a973845374537153615360539143849193819341963154316130b4a85087 box30243_14_gram40_run32_eq (box30243_14_gram40_run64_eq))

def box30243_14_gram40 : Tree 12 := .close 81 0x9631613096baa6b961b9b1a9a9b6b186a1943194a97497837483a97374539143b8918491a681938193419631863154316130a6b98175b1a4b1943194a984a17497837483a973845374537153615360539143849193819341963154316130b4a850878175a3943194a354709397837153615360539143a98193813194a574a17474839143849193819341817584537453715391439043938193415431903180315031
private theorem box30243_14_gram40_checked : box30243_14_gram40.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram39_left = true :=
  Tree.checkToFrom_close_eq box30243_14_gram40_run (by decide +kernel)

private def box30243_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram39_right.bind (run row30243Orientation.signs 32 0x91a7a197a9b6a17474839673765384919781a68193816531a9706130a6b9a9b6a174748396738673706376539143605284919781a681938165315031a97061305087a08697858175a1746083867370637653845374537153954391439043a681768193816081a04190418631953165315431803140316130))).map Grid.toRows)
private def box30243_14_gram41_run0 : Option (Grid 12) := box30243_14_gram41_run0Rows.map Grid.ofRows
private theorem box30243_14_gram41_run0_eq : (box30243_14_gram39_right.bind (run row30243Orientation.signs 32 0x91a7a197a9b6a17474839673765384919781a68193816531a9706130a6b9a9b6a174748396738673706376539143605284919781a681938165315031a97061305087a08697858175a1746083867370637653845374537153954391439043a681768193816081a04190418631953165315431803140316130)) = box30243_14_gram41_run0 := by decide +kernel

private def box30243_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram41_run0.bind (run row30243Orientation.signs 28 0x91a7a197a9b6a17474839673765384919781a68193816531a9706130a6b9a9b6a174748396738673706376539143605284919781a6819381))).map Grid.toRows)
private def box30243_14_gram41_run32 : Option (Grid 12) := box30243_14_gram41_run32Rows.map Grid.ofRows
private theorem box30243_14_gram41_run32_eq : (box30243_14_gram41_run0.bind (run row30243Orientation.signs 28 0x91a7a197a9b6a17474839673765384919781a68193816531a9706130a6b9a9b6a174748396738673706376539143605284919781a6819381)) = box30243_14_gram41_run32 := by decide +kernel

private theorem box30243_14_gram41_run : box30243_14_gram39_right.bind (run row30243Orientation.signs 60 0x91a7a197a9b6a17474839673765384919781a68193816531a9706130a6b9a9b6a174748396738673706376539143605284919781a681938165315031a97061305087a08697858175a1746083867370637653845374537153954391439043a681768193816081a04190418631953165315431803140316130) = box30243_14_gram41_run32 :=
  run_from_eq row30243Orientation.signs 32 28 0x91a7a197a9b6a17474839673765384919781a68193816531a9706130a6b9a9b6a174748396738673706376539143605284919781a681938165315031a97061305087a08697858175a1746083867370637653845374537153954391439043a681768193816081a04190418631953165315431803140316130 box30243_14_gram41_run0_eq (box30243_14_gram41_run32_eq)

def box30243_14_gram41 : Tree 12 := .close 60 0x91a7a197a9b6a17474839673765384919781a68193816531a9706130a6b9a9b6a174748396738673706376539143605284919781a681938165315031a97061305087a08697858175a1746083867370637653845374537153954391439043a681768193816081a04190418631953165315431803140316130
private theorem box30243_14_gram41_checked : box30243_14_gram41.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram39_right = true :=
  Tree.checkToFrom_close_eq box30243_14_gram41_run (by decide +kernel)

def box30243_14_gram39 : Tree 12 := .split 14 0x9381914393819143938191439381a174745360539143504354314031 1 3 (42621922216175) box30243_14_gram40 box30243_14_gram41
private theorem box30243_14_gram39_checked : box30243_14_gram39.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram38_left = true :=
  Tree.checkToFrom_split_eq box30243_14_gram39_run box30243_14_gram39_left_eq box30243_14_gram39_right_eq box30243_14_gram40_checked box30243_14_gram41_checked

private def box30243_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram38_right.bind (run row30243Orientation.signs 32 0xa3b6a3b5a375b365a574a5b3b5a37483b563845374538491b391a681a3819381b361b531653154316130a6b9b196b1868175b394a394b1943194a574748396738673765384537453715361539143b8918491938193416531543161308175b1a4b1943194a174978374837453715391438491a9817681938160819341543180316130b4a88175319471539143938193413194a174914393819341b873845374539143b391938193415431))).map Grid.toRows)
private def box30243_14_gram42_run0 : Option (Grid 12) := box30243_14_gram42_run0Rows.map Grid.ofRows
private theorem box30243_14_gram42_run0_eq : (box30243_14_gram38_right.bind (run row30243Orientation.signs 32 0xa3b6a3b5a375b365a574a5b3b5a37483b563845374538491b391a681a3819381b361b531653154316130a6b9b196b1868175b394a394b1943194a574748396738673765384537453715361539143b8918491938193416531543161308175b1a4b1943194a174978374837453715391438491a9817681938160819341543180316130b4a88175319471539143938193413194a174914393819341b873845374539143b391938193415431)) = box30243_14_gram42_run0 := by decide +kernel

private def box30243_14_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram42_run0.bind (run row30243Orientation.signs 32 0xa3b6a3b5a375b365a574a5b3b5a37483b563845374538491b391a681a3819381b361b531653154316130a6b9b196b1868175b394a394b1943194a574748396738673765384537453715361539143b8918491938193416531543161308175b1a4b1943194a17497837483))).map Grid.toRows)
private def box30243_14_gram42_run32 : Option (Grid 12) := box30243_14_gram42_run32Rows.map Grid.ofRows
private theorem box30243_14_gram42_run32_eq : (box30243_14_gram42_run0.bind (run row30243Orientation.signs 32 0xa3b6a3b5a375b365a574a5b3b5a37483b563845374538491b391a681a3819381b361b531653154316130a6b9b196b1868175b394a394b1943194a574748396738673765384537453715361539143b8918491938193416531543161308175b1a4b1943194a17497837483)) = box30243_14_gram42_run32 := by decide +kernel

private def box30243_14_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram42_run32.bind (run row30243Orientation.signs 21 0xa3b6a3b5a375b365a574a5b3b5a37483b563845374538491b391a681a3819381b361b531653154316130))).map Grid.toRows)
private def box30243_14_gram42_run64 : Option (Grid 12) := box30243_14_gram42_run64Rows.map Grid.ofRows
private theorem box30243_14_gram42_run64_eq : (box30243_14_gram42_run32.bind (run row30243Orientation.signs 21 0xa3b6a3b5a375b365a574a5b3b5a37483b563845374538491b391a681a3819381b361b531653154316130)) = box30243_14_gram42_run64 := by decide +kernel

private theorem box30243_14_gram42_run : box30243_14_gram38_right.bind (run row30243Orientation.signs 85 0xa3b6a3b5a375b365a574a5b3b5a37483b563845374538491b391a681a3819381b361b531653154316130a6b9b196b1868175b394a394b1943194a574748396738673765384537453715361539143b8918491938193416531543161308175b1a4b1943194a174978374837453715391438491a9817681938160819341543180316130b4a88175319471539143938193413194a174914393819341b873845374539143b391938193415431) = box30243_14_gram42_run64 :=
  run_from_eq row30243Orientation.signs 32 53 0xa3b6a3b5a375b365a574a5b3b5a37483b563845374538491b391a681a3819381b361b531653154316130a6b9b196b1868175b394a394b1943194a574748396738673765384537453715361539143b8918491938193416531543161308175b1a4b1943194a174978374837453715391438491a9817681938160819341543180316130b4a88175319471539143938193413194a174914393819341b873845374539143b391938193415431 box30243_14_gram42_run0_eq (run_from_eq row30243Orientation.signs 32 21 0xa3b6a3b5a375b365a574a5b3b5a37483b563845374538491b391a681a3819381b361b531653154316130a6b9b196b1868175b394a394b1943194a574748396738673765384537453715361539143b8918491938193416531543161308175b1a4b1943194a17497837483 box30243_14_gram42_run32_eq (box30243_14_gram42_run64_eq))

def box30243_14_gram42 : Tree 12 := .close 85 0xa3b6a3b5a375b365a574a5b3b5a37483b563845374538491b391a681a3819381b361b531653154316130a6b9b196b1868175b394a394b1943194a574748396738673765384537453715361539143b8918491938193416531543161308175b1a4b1943194a174978374837453715391438491a9817681938160819341543180316130b4a88175319471539143938193413194a174914393819341b873845374539143b391938193415431
private theorem box30243_14_gram42_checked : box30243_14_gram42.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram38_right = true :=
  Tree.checkToFrom_close_eq box30243_14_gram42_run (by decide +kernel)

def box30243_14_gram38 : Tree 12 := .split 14 0x914393819143938191439381b1949143938181759184845371535431 3 4 (90150088691301) box30243_14_gram39 box30243_14_gram42
private theorem box30243_14_gram38_checked : box30243_14_gram38.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram37_left = true :=
  Tree.checkToFrom_split_eq box30243_14_gram38_run box30243_14_gram38_left_eq box30243_14_gram38_right_eq box30243_14_gram39_checked box30243_14_gram42_checked

private def box30243_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram37_right.bind (run row30243Orientation.signs 32 0x91439381914393819143938191439381914393819143938191439381908191749143a6819381b786a186a08691649673867380737063765374535461653164316031613081759384918460838673a073716370637653845364537153615360535043a68176819381a34165315431803140316130))).map Grid.toRows)
private def box30243_14_gram43_run0 : Option (Grid 12) := box30243_14_gram43_run0Rows.map Grid.ofRows
private theorem box30243_14_gram43_run0_eq : (box30243_14_gram37_right.bind (run row30243Orientation.signs 32 0x91439381914393819143938191439381914393819143938191439381908191749143a6819381b786a186a08691649673867380737063765374535461653164316031613081759384918460838673a073716370637653845364537153615360535043a68176819381a34165315431803140316130)) = box30243_14_gram43_run0 := by decide +kernel

private def box30243_14_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram43_run0.bind (run row30243Orientation.signs 26 0x91439381914393819143938191439381914393819143938191439381908191749143a6819381b786a186a0869164967386738073))).map Grid.toRows)
private def box30243_14_gram43_run32 : Option (Grid 12) := box30243_14_gram43_run32Rows.map Grid.ofRows
private theorem box30243_14_gram43_run32_eq : (box30243_14_gram43_run0.bind (run row30243Orientation.signs 26 0x91439381914393819143938191439381914393819143938191439381908191749143a6819381b786a186a0869164967386738073)) = box30243_14_gram43_run32 := by decide +kernel

private theorem box30243_14_gram43_run : box30243_14_gram37_right.bind (run row30243Orientation.signs 58 0x91439381914393819143938191439381914393819143938191439381908191749143a6819381b786a186a08691649673867380737063765374535461653164316031613081759384918460838673a073716370637653845364537153615360535043a68176819381a34165315431803140316130) = box30243_14_gram43_run32 :=
  run_from_eq row30243Orientation.signs 32 26 0x91439381914393819143938191439381914393819143938191439381908191749143a6819381b786a186a08691649673867380737063765374535461653164316031613081759384918460838673a073716370637653845364537153615360535043a68176819381a34165315431803140316130 box30243_14_gram43_run0_eq (box30243_14_gram43_run32_eq)

private def box30243_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram43_run32 0 0 3 4 (90150088691301) false).map Grid.toRows)
private def box30243_14_gram43_left : Option (Grid 12) := box30243_14_gram43_leftRows.map Grid.ofRows
private theorem box30243_14_gram43_left_eq : splitChild? row30243Orientation.signs box30243_14_gram43_run32 0 0 3 4 (90150088691301) false = box30243_14_gram43_left := by decide +kernel

private def box30243_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram43_run32 0 0 3 4 (90150088691301) true).map Grid.toRows)
private def box30243_14_gram43_right : Option (Grid 12) := box30243_14_gram43_rightRows.map Grid.ofRows
private theorem box30243_14_gram43_right_eq : splitChild? row30243Orientation.signs box30243_14_gram43_run32 0 0 3 4 (90150088691301) true = box30243_14_gram43_right := by decide +kernel

private def box30243_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram43_left.bind (run row30243Orientation.signs 32 0xa087a8b6a086b891a681a6b8b1869143b891b186b1a4b896a186b4767453968193815461a6b964b9a9b6b4769673914396819381a97074539143904397819381914393819143938191439381a04164314031))).map Grid.toRows)
private def box30243_14_gram44_run0 : Option (Grid 12) := box30243_14_gram44_run0Rows.map Grid.ofRows
private theorem box30243_14_gram44_run0_eq : (box30243_14_gram43_left.bind (run row30243Orientation.signs 32 0xa087a8b6a086b891a681a6b8b1869143b891b186b1a4b896a186b4767453968193815461a6b964b9a9b6b4769673914396819381a97074539143904397819381914393819143938191439381a04164314031)) = box30243_14_gram44_run0 := by decide +kernel

private def box30243_14_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram44_run0.bind (run row30243Orientation.signs 9 0xa087a8b6a086b891a681a6b8b1869143b891))).map Grid.toRows)
private def box30243_14_gram44_run32 : Option (Grid 12) := box30243_14_gram44_run32Rows.map Grid.ofRows
private theorem box30243_14_gram44_run32_eq : (box30243_14_gram44_run0.bind (run row30243Orientation.signs 9 0xa087a8b6a086b891a681a6b8b1869143b891)) = box30243_14_gram44_run32 := by decide +kernel

private theorem box30243_14_gram44_run : box30243_14_gram43_left.bind (run row30243Orientation.signs 41 0xa087a8b6a086b891a681a6b8b1869143b891b186b1a4b896a186b4767453968193815461a6b964b9a9b6b4769673914396819381a97074539143904397819381914393819143938191439381a04164314031) = box30243_14_gram44_run32 :=
  run_from_eq row30243Orientation.signs 32 9 0xa087a8b6a086b891a681a6b8b1869143b891b186b1a4b896a186b4767453968193815461a6b964b9a9b6b4769673914396819381a97074539143904397819381914393819143938191439381a04164314031 box30243_14_gram44_run0_eq (box30243_14_gram44_run32_eq)

def box30243_14_gram44 : Tree 12 := .close 41 0xa087a8b6a086b891a681a6b8b1869143b891b186b1a4b896a186b4767453968193815461a6b964b9a9b6b4769673914396819381a97074539143904397819381914393819143938191439381a04164314031
private theorem box30243_14_gram44_checked : box30243_14_gram44.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram43_left = true :=
  Tree.checkToFrom_close_eq box30243_14_gram44_run (by decide +kernel)

private def box30243_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram43_right.bind (run row30243Orientation.signs 32 0xa087a8b6b891b186b891b186b1a4a6b9a9b6b896a1869673914396819381a6b9a9b69673914396819381a970a086b4767453914390438043849193815461645391439381a0414031))).map Grid.toRows)
private def box30243_14_gram45_run0 : Option (Grid 12) := box30243_14_gram45_run0Rows.map Grid.ofRows
private theorem box30243_14_gram45_run0_eq : (box30243_14_gram43_right.bind (run row30243Orientation.signs 32 0xa087a8b6b891b186b891b186b1a4a6b9a9b6b896a1869673914396819381a6b9a9b69673914396819381a970a086b4767453914390438043849193815461645391439381a0414031)) = box30243_14_gram45_run0 := by decide +kernel

private def box30243_14_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram45_run0.bind (run row30243Orientation.signs 4 0xa087a8b6b891b186))).map Grid.toRows)
private def box30243_14_gram45_run32 : Option (Grid 12) := box30243_14_gram45_run32Rows.map Grid.ofRows
private theorem box30243_14_gram45_run32_eq : (box30243_14_gram45_run0.bind (run row30243Orientation.signs 4 0xa087a8b6b891b186)) = box30243_14_gram45_run32 := by decide +kernel

private theorem box30243_14_gram45_run : box30243_14_gram43_right.bind (run row30243Orientation.signs 36 0xa087a8b6b891b186b891b186b1a4a6b9a9b6b896a1869673914396819381a6b9a9b69673914396819381a970a086b4767453914390438043849193815461645391439381a0414031) = box30243_14_gram45_run32 :=
  run_from_eq row30243Orientation.signs 32 4 0xa087a8b6b891b186b891b186b1a4a6b9a9b6b896a1869673914396819381a6b9a9b69673914396819381a970a086b4767453914390438043849193815461645391439381a0414031 box30243_14_gram45_run0_eq (box30243_14_gram45_run32_eq)

def box30243_14_gram45 : Tree 12 := .close 36 0xa087a8b6b891b186b891b186b1a4a6b9a9b6b896a1869673914396819381a6b9a9b69673914396819381a970a086b4767453914390438043849193815461645391439381a0414031
private theorem box30243_14_gram45_checked : box30243_14_gram45.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram43_right = true :=
  Tree.checkToFrom_close_eq box30243_14_gram45_run (by decide +kernel)

def box30243_14_gram43 : Tree 12 := .split 58 0x91439381914393819143938191439381914393819143938191439381908191749143a6819381b786a186a08691649673867380737063765374535461653164316031613081759384918460838673a073716370637653845364537153615360535043a68176819381a34165315431803140316130 3 4 (90150088691301) box30243_14_gram44 box30243_14_gram45
private theorem box30243_14_gram43_checked : box30243_14_gram43.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram37_right = true :=
  Tree.checkToFrom_split_eq box30243_14_gram43_run box30243_14_gram43_left_eq box30243_14_gram43_right_eq box30243_14_gram44_checked box30243_14_gram45_checked

def box30243_14_gram37 : Tree 12 := .split 2 0x54836430 1 3 (56465482173640) box30243_14_gram38 box30243_14_gram43
private theorem box30243_14_gram37_checked : box30243_14_gram37.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram36_left = true :=
  Tree.checkToFrom_split_eq box30243_14_gram37_run box30243_14_gram37_left_eq box30243_14_gram37_right_eq box30243_14_gram38_checked box30243_14_gram43_checked

private def box30243_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram36_right.bind (run row30243Orientation.signs 1 0x6453))).map Grid.toRows)
private def box30243_14_gram46_run0 : Option (Grid 12) := box30243_14_gram46_run0Rows.map Grid.ofRows
private theorem box30243_14_gram46_run0_eq : (box30243_14_gram36_right.bind (run row30243Orientation.signs 1 0x6453)) = box30243_14_gram46_run0 := by decide +kernel

private theorem box30243_14_gram46_run : box30243_14_gram36_right.bind (run row30243Orientation.signs 1 0x6453) = box30243_14_gram46_run0 :=
  box30243_14_gram46_run0_eq

private def box30243_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram46_run0 0 0 1 3 (56465482173640) false).map Grid.toRows)
private def box30243_14_gram46_left : Option (Grid 12) := box30243_14_gram46_leftRows.map Grid.ofRows
private theorem box30243_14_gram46_left_eq : splitChild? row30243Orientation.signs box30243_14_gram46_run0 0 0 1 3 (56465482173640) false = box30243_14_gram46_left := by decide +kernel

private def box30243_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram46_run0 0 0 1 3 (56465482173640) true).map Grid.toRows)
private def box30243_14_gram46_right : Option (Grid 12) := box30243_14_gram46_rightRows.map Grid.ofRows
private theorem box30243_14_gram46_right_eq : splitChild? row30243Orientation.signs box30243_14_gram46_run0 0 0 1 3 (56465482173640) true = box30243_14_gram46_right := by decide +kernel

private def box30243_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram46_left.bind (run row30243Orientation.signs 27 0x938193419175958391439381934181753194715391439381934131949143938193419174745391439381543181759184548371538431))).map Grid.toRows)
private def box30243_14_gram47_run0 : Option (Grid 12) := box30243_14_gram47_run0Rows.map Grid.ofRows
private theorem box30243_14_gram47_run0_eq : (box30243_14_gram46_left.bind (run row30243Orientation.signs 27 0x938193419175958391439381934181753194715391439381934131949143938193419174745391439381543181759184548371538431)) = box30243_14_gram47_run0 := by decide +kernel

private theorem box30243_14_gram47_run : box30243_14_gram46_left.bind (run row30243Orientation.signs 27 0x938193419175958391439381934181753194715391439381934131949143938193419174745391439381543181759184548371538431) = box30243_14_gram47_run0 :=
  box30243_14_gram47_run0_eq

def box30243_14_gram47 : Tree 12 := .close 27 0x938193419175958391439381934181753194715391439381934131949143938193419174745391439381543181759184548371538431
private theorem box30243_14_gram47_checked : box30243_14_gram47.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram46_left = true :=
  Tree.checkToFrom_close_eq box30243_14_gram47_run (by decide +kernel)

private def box30243_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram46_right.bind (run row30243Orientation.signs 28 0x8491938190819174867380737063765374539143546165316431643061308175608386737163765371536153768193816531803140316130))).map Grid.toRows)
private def box30243_14_gram48_run0 : Option (Grid 12) := box30243_14_gram48_run0Rows.map Grid.ofRows
private theorem box30243_14_gram48_run0_eq : (box30243_14_gram46_right.bind (run row30243Orientation.signs 28 0x8491938190819174867380737063765374539143546165316431643061308175608386737163765371536153768193816531803140316130)) = box30243_14_gram48_run0 := by decide +kernel

private theorem box30243_14_gram48_run : box30243_14_gram46_right.bind (run row30243Orientation.signs 28 0x8491938190819174867380737063765374539143546165316431643061308175608386737163765371536153768193816531803140316130) = box30243_14_gram48_run0 :=
  box30243_14_gram48_run0_eq

private def box30243_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram48_run0 0 0 3 4 (124201326705931) false).map Grid.toRows)
private def box30243_14_gram48_left : Option (Grid 12) := box30243_14_gram48_leftRows.map Grid.ofRows
private theorem box30243_14_gram48_left_eq : splitChild? row30243Orientation.signs box30243_14_gram48_run0 0 0 3 4 (124201326705931) false = box30243_14_gram48_left := by decide +kernel

private def box30243_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram48_run0 0 0 3 4 (124201326705931) true).map Grid.toRows)
private def box30243_14_gram48_right : Option (Grid 12) := box30243_14_gram48_rightRows.map Grid.ofRows
private theorem box30243_14_gram48_right_eq : splitChild? row30243Orientation.signs box30243_14_gram48_run0 0 0 3 4 (124201326705931) true = box30243_14_gram48_right := by decide +kernel

private def box30243_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram48_left.bind (run row30243Orientation.signs 32 0xa81080a7a087a8b6a0868043b8918491a681a041a6b9a9b6b196b186a186914396819341a970a6b9a9b6b8969384967391438491978196819341a970a086b1a493849143904380438491a6819341a041b4a89384a1748453745391434031))).map Grid.toRows)
private def box30243_14_gram49_run0 : Option (Grid 12) := box30243_14_gram49_run0Rows.map Grid.ofRows
private theorem box30243_14_gram49_run0_eq : (box30243_14_gram48_left.bind (run row30243Orientation.signs 32 0xa81080a7a087a8b6a0868043b8918491a681a041a6b9a9b6b196b186a186914396819341a970a6b9a9b6b8969384967391438491978196819341a970a086b1a493849143904380438491a6819341a041b4a89384a1748453745391434031)) = box30243_14_gram49_run0 := by decide +kernel

private def box30243_14_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram49_run0.bind (run row30243Orientation.signs 15 0xa81080a7a087a8b6a0868043b8918491a681a041a6b9a9b6b196b186a186))).map Grid.toRows)
private def box30243_14_gram49_run32 : Option (Grid 12) := box30243_14_gram49_run32Rows.map Grid.ofRows
private theorem box30243_14_gram49_run32_eq : (box30243_14_gram49_run0.bind (run row30243Orientation.signs 15 0xa81080a7a087a8b6a0868043b8918491a681a041a6b9a9b6b196b186a186)) = box30243_14_gram49_run32 := by decide +kernel

private theorem box30243_14_gram49_run : box30243_14_gram48_left.bind (run row30243Orientation.signs 47 0xa81080a7a087a8b6a0868043b8918491a681a041a6b9a9b6b196b186a186914396819341a970a6b9a9b6b8969384967391438491978196819341a970a086b1a493849143904380438491a6819341a041b4a89384a1748453745391434031) = box30243_14_gram49_run32 :=
  run_from_eq row30243Orientation.signs 32 15 0xa81080a7a087a8b6a0868043b8918491a681a041a6b9a9b6b196b186a186914396819341a970a6b9a9b6b8969384967391438491978196819341a970a086b1a493849143904380438491a6819341a041b4a89384a1748453745391434031 box30243_14_gram49_run0_eq (box30243_14_gram49_run32_eq)

def box30243_14_gram49 : Tree 12 := .close 47 0xa81080a7a087a8b6a0868043b8918491a681a041a6b9a9b6b196b186a186914396819341a970a6b9a9b6b8969384967391438491978196819341a970a086b1a493849143904380438491a6819341a041b4a89384a1748453745391434031
private theorem box30243_14_gram49_checked : box30243_14_gram49.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram48_left = true :=
  Tree.checkToFrom_close_eq box30243_14_gram49_run (by decide +kernel)

private def box30243_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram48_right.bind (run row30243Orientation.signs 9 0x819484535461653161303194938484536453))).map Grid.toRows)
private def box30243_14_gram50_run0 : Option (Grid 12) := box30243_14_gram50_run0Rows.map Grid.ofRows
private theorem box30243_14_gram50_run0_eq : (box30243_14_gram48_right.bind (run row30243Orientation.signs 9 0x819484535461653161303194938484536453)) = box30243_14_gram50_run0 := by decide +kernel

private theorem box30243_14_gram50_run : box30243_14_gram48_right.bind (run row30243Orientation.signs 9 0x819484535461653161303194938484536453) = box30243_14_gram50_run0 :=
  box30243_14_gram50_run0_eq

def box30243_14_gram50 : Tree 12 := .close 9 0x819484535461653161303194938484536453
private theorem box30243_14_gram50_checked : box30243_14_gram50.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram48_right = true :=
  Tree.checkToFrom_close_eq box30243_14_gram50_run (by decide +kernel)

def box30243_14_gram48 : Tree 12 := .split 28 0x8491938190819174867380737063765374539143546165316431643061308175608386737163765371536153768193816531803140316130 3 4 (124201326705931) box30243_14_gram49 box30243_14_gram50
private theorem box30243_14_gram48_checked : box30243_14_gram48.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram46_right = true :=
  Tree.checkToFrom_split_eq box30243_14_gram48_run box30243_14_gram48_left_eq box30243_14_gram48_right_eq box30243_14_gram49_checked box30243_14_gram50_checked

def box30243_14_gram46 : Tree 12 := .split 1 0x6453 1 3 (56465482173640) box30243_14_gram47 box30243_14_gram48
private theorem box30243_14_gram46_checked : box30243_14_gram46.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram36_right = true :=
  Tree.checkToFrom_split_eq box30243_14_gram46_run box30243_14_gram46_left_eq box30243_14_gram46_right_eq box30243_14_gram47_checked box30243_14_gram48_checked

def box30243_14_gram36 : Tree 12 := .split 2 0x71837153 3 4 (107175707698616) box30243_14_gram37 box30243_14_gram46
private theorem box30243_14_gram36_checked : box30243_14_gram36.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram35_left = true :=
  Tree.checkToFrom_split_eq box30243_14_gram36_run box30243_14_gram36_left_eq box30243_14_gram36_right_eq box30243_14_gram37_checked box30243_14_gram46_checked

private def box30243_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram35_right.bind (run row30243Orientation.signs 2 0x61536130))).map Grid.toRows)
private def box30243_14_gram51_run0 : Option (Grid 12) := box30243_14_gram51_run0Rows.map Grid.ofRows
private theorem box30243_14_gram51_run0_eq : (box30243_14_gram35_right.bind (run row30243Orientation.signs 2 0x61536130)) = box30243_14_gram51_run0 := by decide +kernel

private theorem box30243_14_gram51_run : box30243_14_gram35_right.bind (run row30243Orientation.signs 2 0x61536130) = box30243_14_gram51_run0 :=
  box30243_14_gram51_run0_eq

def box30243_14_gram51 : Tree 12 := .close 2 0x61536130
private theorem box30243_14_gram51_checked : box30243_14_gram51.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram35_right = true :=
  Tree.checkToFrom_close_eq box30243_14_gram51_run (by decide +kernel)

def box30243_14_gram35 : Tree 12 := .split 0 0x0 1 3 (84152602088570) box30243_14_gram36 box30243_14_gram51
private theorem box30243_14_gram35_checked : box30243_14_gram35.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram34_left = true :=
  Tree.checkToFrom_split_eq box30243_14_gram35_run box30243_14_gram35_left_eq box30243_14_gram35_right_eq box30243_14_gram36_checked box30243_14_gram51_checked

private theorem box30243_14_gram52_run : box30243_14_gram34_right.bind (run row30243Orientation.signs 0 0x0) = box30243_14_gram34_right :=
  run_from_zero row30243Orientation.signs 0 box30243_14_gram34_right

private def box30243_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram34_right 0 0 1 3 (84152602088570) false).map Grid.toRows)
private def box30243_14_gram52_left : Option (Grid 12) := box30243_14_gram52_leftRows.map Grid.ofRows
private theorem box30243_14_gram52_left_eq : splitChild? row30243Orientation.signs box30243_14_gram34_right 0 0 1 3 (84152602088570) false = box30243_14_gram52_left := by decide +kernel

private def box30243_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram34_right 0 0 1 3 (84152602088570) true).map Grid.toRows)
private def box30243_14_gram52_right : Option (Grid 12) := box30243_14_gram52_rightRows.map Grid.ofRows
private theorem box30243_14_gram52_right_eq : splitChild? row30243Orientation.signs box30243_14_gram34_right 0 0 1 3 (84152602088570) true = box30243_14_gram52_right := by decide +kernel

private def box30243_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram52_left.bind (run row30243Orientation.signs 1 0x7183))).map Grid.toRows)
private def box30243_14_gram53_run0 : Option (Grid 12) := box30243_14_gram53_run0Rows.map Grid.ofRows
private theorem box30243_14_gram53_run0_eq : (box30243_14_gram52_left.bind (run row30243Orientation.signs 1 0x7183)) = box30243_14_gram53_run0 := by decide +kernel

private theorem box30243_14_gram53_run : box30243_14_gram52_left.bind (run row30243Orientation.signs 1 0x7183) = box30243_14_gram53_run0 :=
  box30243_14_gram53_run0_eq

private def box30243_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram53_run0 0 0 3 4 (175278183727876) false).map Grid.toRows)
private def box30243_14_gram53_left : Option (Grid 12) := box30243_14_gram53_leftRows.map Grid.ofRows
private theorem box30243_14_gram53_left_eq : splitChild? row30243Orientation.signs box30243_14_gram53_run0 0 0 3 4 (175278183727876) false = box30243_14_gram53_left := by decide +kernel

private def box30243_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram53_run0 0 0 3 4 (175278183727876) true).map Grid.toRows)
private def box30243_14_gram53_right : Option (Grid 12) := box30243_14_gram53_rightRows.map Grid.ofRows
private theorem box30243_14_gram53_right_eq : splitChild? row30243Orientation.signs box30243_14_gram53_run0 0 0 3 4 (175278183727876) true = box30243_14_gram53_right := by decide +kernel

private def box30243_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram53_left.bind (run row30243Orientation.signs 3 0x649764535473))).map Grid.toRows)
private def box30243_14_gram54_run0 : Option (Grid 12) := box30243_14_gram54_run0Rows.map Grid.ofRows
private theorem box30243_14_gram54_run0_eq : (box30243_14_gram53_left.bind (run row30243Orientation.signs 3 0x649764535473)) = box30243_14_gram54_run0 := by decide +kernel

private theorem box30243_14_gram54_run : box30243_14_gram53_left.bind (run row30243Orientation.signs 3 0x649764535473) = box30243_14_gram54_run0 :=
  box30243_14_gram54_run0_eq

private def box30243_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram54_run0 0 0 1 3 (56465482173640) false).map Grid.toRows)
private def box30243_14_gram54_left : Option (Grid 12) := box30243_14_gram54_leftRows.map Grid.ofRows
private theorem box30243_14_gram54_left_eq : splitChild? row30243Orientation.signs box30243_14_gram54_run0 0 0 1 3 (56465482173640) false = box30243_14_gram54_left := by decide +kernel

private def box30243_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_14_gram54_run0 0 0 1 3 (56465482173640) true).map Grid.toRows)
private def box30243_14_gram54_right : Option (Grid 12) := box30243_14_gram54_rightRows.map Grid.ofRows
private theorem box30243_14_gram54_right_eq : splitChild? row30243Orientation.signs box30243_14_gram54_run0 0 0 1 3 (56465482173640) true = box30243_14_gram54_right := by decide +kernel

private def box30243_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram54_left.bind (run row30243Orientation.signs 8 0xa743a38174518175a18381537153a341))).map Grid.toRows)
private def box30243_14_gram55_run0 : Option (Grid 12) := box30243_14_gram55_run0Rows.map Grid.ofRows
private theorem box30243_14_gram55_run0_eq : (box30243_14_gram54_left.bind (run row30243Orientation.signs 8 0xa743a38174518175a18381537153a341)) = box30243_14_gram55_run0 := by decide +kernel

private theorem box30243_14_gram55_run : box30243_14_gram54_left.bind (run row30243Orientation.signs 8 0xa743a38174518175a18381537153a341) = box30243_14_gram55_run0 :=
  box30243_14_gram55_run0_eq

def box30243_14_gram55 : Tree 12 := .close 8 0xa743a38174518175a18381537153a341
private theorem box30243_14_gram55_checked : box30243_14_gram55.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram54_left = true :=
  Tree.checkToFrom_close_eq box30243_14_gram55_run (by decide +kernel)

private def box30243_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram54_right.bind (run row30243Orientation.signs 13 0x7461645165316431643061306083746376537153615380314031))).map Grid.toRows)
private def box30243_14_gram56_run0 : Option (Grid 12) := box30243_14_gram56_run0Rows.map Grid.ofRows
private theorem box30243_14_gram56_run0_eq : (box30243_14_gram54_right.bind (run row30243Orientation.signs 13 0x7461645165316431643061306083746376537153615380314031)) = box30243_14_gram56_run0 := by decide +kernel

private theorem box30243_14_gram56_run : box30243_14_gram54_right.bind (run row30243Orientation.signs 13 0x7461645165316431643061306083746376537153615380314031) = box30243_14_gram56_run0 :=
  box30243_14_gram56_run0_eq

def box30243_14_gram56 : Tree 12 := .close 13 0x7461645165316431643061306083746376537153615380314031
private theorem box30243_14_gram56_checked : box30243_14_gram56.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram54_right = true :=
  Tree.checkToFrom_close_eq box30243_14_gram56_run (by decide +kernel)

def box30243_14_gram54 : Tree 12 := .split 3 0x649764535473 1 3 (56465482173640) box30243_14_gram55 box30243_14_gram56
private theorem box30243_14_gram54_checked : box30243_14_gram54.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram53_left = true :=
  Tree.checkToFrom_split_eq box30243_14_gram54_run box30243_14_gram54_left_eq box30243_14_gram54_right_eq box30243_14_gram55_checked box30243_14_gram56_checked

private def box30243_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram53_right.bind (run row30243Orientation.signs 1 0x7043))).map Grid.toRows)
private def box30243_14_gram57_run0 : Option (Grid 12) := box30243_14_gram57_run0Rows.map Grid.ofRows
private theorem box30243_14_gram57_run0_eq : (box30243_14_gram53_right.bind (run row30243Orientation.signs 1 0x7043)) = box30243_14_gram57_run0 := by decide +kernel

private theorem box30243_14_gram57_run : box30243_14_gram53_right.bind (run row30243Orientation.signs 1 0x7043) = box30243_14_gram57_run0 :=
  box30243_14_gram57_run0_eq

def box30243_14_gram57 : Tree 12 := .close 1 0x7043
private theorem box30243_14_gram57_checked : box30243_14_gram57.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram53_right = true :=
  Tree.checkToFrom_close_eq box30243_14_gram57_run (by decide +kernel)

def box30243_14_gram53 : Tree 12 := .split 1 0x7183 3 4 (175278183727876) box30243_14_gram54 box30243_14_gram57
private theorem box30243_14_gram53_checked : box30243_14_gram53.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram52_left = true :=
  Tree.checkToFrom_split_eq box30243_14_gram53_run box30243_14_gram53_left_eq box30243_14_gram53_right_eq box30243_14_gram54_checked box30243_14_gram57_checked

private def box30243_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_14_gram52_right.bind (run row30243Orientation.signs 2 0x61536130))).map Grid.toRows)
private def box30243_14_gram58_run0 : Option (Grid 12) := box30243_14_gram58_run0Rows.map Grid.ofRows
private theorem box30243_14_gram58_run0_eq : (box30243_14_gram52_right.bind (run row30243Orientation.signs 2 0x61536130)) = box30243_14_gram58_run0 := by decide +kernel

private theorem box30243_14_gram58_run : box30243_14_gram52_right.bind (run row30243Orientation.signs 2 0x61536130) = box30243_14_gram58_run0 :=
  box30243_14_gram58_run0_eq

def box30243_14_gram58 : Tree 12 := .close 2 0x61536130
private theorem box30243_14_gram58_checked : box30243_14_gram58.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram52_right = true :=
  Tree.checkToFrom_close_eq box30243_14_gram58_run (by decide +kernel)

def box30243_14_gram52 : Tree 12 := .split 0 0x0 1 3 (84152602088570) box30243_14_gram53 box30243_14_gram58
private theorem box30243_14_gram52_checked : box30243_14_gram52.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram34_right = true :=
  Tree.checkToFrom_split_eq box30243_14_gram52_run box30243_14_gram52_left_eq box30243_14_gram52_right_eq box30243_14_gram53_checked box30243_14_gram58_checked

def box30243_14_gram34 : Tree 12 := .split 0 0x0 3 4 (141226945713246) box30243_14_gram35 box30243_14_gram52
theorem box30243_14_gram34_checked : box30243_14_gram34.checkToFrom row30243Orientation.signs (fun _ => false) box30243_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box30243_14_gram34_run box30243_14_gram34_left_eq box30243_14_gram34_right_eq box30243_14_gram35_checked box30243_14_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
