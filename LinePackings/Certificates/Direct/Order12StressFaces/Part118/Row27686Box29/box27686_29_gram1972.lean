module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_29_gram1972_run : box27686_29_gram1971_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1971_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1971_left

private def box27686_29_gram1972_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1971_left 0 0 1 7 (-40357871039510) false).map Grid.toRows)
private def box27686_29_gram1972_left : Option (Grid 12) := box27686_29_gram1972_leftRows.map Grid.ofRows
private theorem box27686_29_gram1972_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1971_left 0 0 1 7 (-40357871039510) false = box27686_29_gram1972_left := by decide +kernel

private def box27686_29_gram1972_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1971_left 0 0 1 7 (-40357871039510) true).map Grid.toRows)
private def box27686_29_gram1972_right : Option (Grid 12) := box27686_29_gram1972_rightRows.map Grid.ofRows
private theorem box27686_29_gram1972_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1971_left 0 0 1 7 (-40357871039510) true = box27686_29_gram1972_right := by decide +kernel

private def box27686_29_gram1973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1972_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_29_gram1973_run0 : Option (Grid 12) := box27686_29_gram1973_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1973_run0_eq : (box27686_29_gram1972_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_29_gram1973_run0 := by decide +kernel

private theorem box27686_29_gram1973_run : box27686_29_gram1972_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_29_gram1973_run0 :=
  box27686_29_gram1973_run0_eq

private def box27686_29_gram1973_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1973_run0 0 0 3 7 (97735383607242) false).map Grid.toRows)
private def box27686_29_gram1973_left : Option (Grid 12) := box27686_29_gram1973_leftRows.map Grid.ofRows
private theorem box27686_29_gram1973_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1973_run0 0 0 3 7 (97735383607242) false = box27686_29_gram1973_left := by decide +kernel

private def box27686_29_gram1973_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1973_run0 0 0 3 7 (97735383607242) true).map Grid.toRows)
private def box27686_29_gram1973_right : Option (Grid 12) := box27686_29_gram1973_rightRows.map Grid.ofRows
private theorem box27686_29_gram1973_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1973_run0 0 0 3 7 (97735383607242) true = box27686_29_gram1973_right := by decide +kernel

private def box27686_29_gram1974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1973_left.bind (run row27686Orientation.signs 7 0x6372765363722173327053717031))).map Grid.toRows)
private def box27686_29_gram1974_run0 : Option (Grid 12) := box27686_29_gram1974_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1974_run0_eq : (box27686_29_gram1973_left.bind (run row27686Orientation.signs 7 0x6372765363722173327053717031)) = box27686_29_gram1974_run0 := by decide +kernel

private theorem box27686_29_gram1974_run : box27686_29_gram1973_left.bind (run row27686Orientation.signs 7 0x6372765363722173327053717031) = box27686_29_gram1974_run0 :=
  box27686_29_gram1974_run0_eq

private def box27686_29_gram1974_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1974_run0 0 0 1 10 (102453057852047) false).map Grid.toRows)
private def box27686_29_gram1974_left : Option (Grid 12) := box27686_29_gram1974_leftRows.map Grid.ofRows
private theorem box27686_29_gram1974_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1974_run0 0 0 1 10 (102453057852047) false = box27686_29_gram1974_left := by decide +kernel

private def box27686_29_gram1974_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1974_run0 0 0 1 10 (102453057852047) true).map Grid.toRows)
private def box27686_29_gram1974_right : Option (Grid 12) := box27686_29_gram1974_rightRows.map Grid.ofRows
private theorem box27686_29_gram1974_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1974_run0 0 0 1 10 (102453057852047) true = box27686_29_gram1974_right := by decide +kernel

private def box27686_29_gram1975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1974_left.bind (run row27686Orientation.signs 21 0x765363529840637284a052738073765363726152537143a787a3a2735273a073765375a184a1a471a371))).map Grid.toRows)
private def box27686_29_gram1975_run0 : Option (Grid 12) := box27686_29_gram1975_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1975_run0_eq : (box27686_29_gram1974_left.bind (run row27686Orientation.signs 21 0x765363529840637284a052738073765363726152537143a787a3a2735273a073765375a184a1a471a371)) = box27686_29_gram1975_run0 := by decide +kernel

private theorem box27686_29_gram1975_run : box27686_29_gram1974_left.bind (run row27686Orientation.signs 21 0x765363529840637284a052738073765363726152537143a787a3a2735273a073765375a184a1a471a371) = box27686_29_gram1975_run0 :=
  box27686_29_gram1975_run0_eq

private def box27686_29_gram1975_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1975_run0 0 0 1 7 (-45873244227345) false).map Grid.toRows)
private def box27686_29_gram1975_left : Option (Grid 12) := box27686_29_gram1975_leftRows.map Grid.ofRows
private theorem box27686_29_gram1975_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1975_run0 0 0 1 7 (-45873244227345) false = box27686_29_gram1975_left := by decide +kernel

private def box27686_29_gram1975_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1975_run0 0 0 1 7 (-45873244227345) true).map Grid.toRows)
private def box27686_29_gram1975_right : Option (Grid 12) := box27686_29_gram1975_rightRows.map Grid.ofRows
private theorem box27686_29_gram1975_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1975_run0 0 0 1 7 (-45873244227345) true = box27686_29_gram1975_right := by decide +kernel

private def box27686_29_gram1976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1975_left.bind (run row27686Orientation.signs 30 0x98b696758675978385739753984387a185a1537195418541762196b884a7617587a381938673217398439143763275a184a154a1a471a37163714371))).map Grid.toRows)
private def box27686_29_gram1976_run0 : Option (Grid 12) := box27686_29_gram1976_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1976_run0_eq : (box27686_29_gram1975_left.bind (run row27686Orientation.signs 30 0x98b696758675978385739753984387a185a1537195418541762196b884a7617587a381938673217398439143763275a184a154a1a471a37163714371)) = box27686_29_gram1976_run0 := by decide +kernel

private theorem box27686_29_gram1976_run : box27686_29_gram1975_left.bind (run row27686Orientation.signs 30 0x98b696758675978385739753984387a185a1537195418541762196b884a7617587a381938673217398439143763275a184a154a1a471a37163714371) = box27686_29_gram1976_run0 :=
  box27686_29_gram1976_run0_eq

def box27686_29_gram1976 : Tree 12 := .close 30 0x98b696758675978385739753984387a185a1537195418541762196b884a7617587a381938673217398439143763275a184a154a1a471a37163714371
private theorem box27686_29_gram1976_checked : box27686_29_gram1976.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1975_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1976_run (by decide +kernel)

private def box27686_29_gram1977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1975_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758675978385739753984387a1867153719541762184a021a043a761a5a67587a38193a0738073a6539143a072635275a154a1a4715471a37153714371a2717031))).map Grid.toRows)
private def box27686_29_gram1977_run0 : Option (Grid 12) := box27686_29_gram1977_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1977_run0_eq : (box27686_29_gram1975_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758675978385739753984387a1867153719541762184a021a043a761a5a67587a38193a0738073a6539143a072635275a154a1a4715471a37153714371a2717031)) = box27686_29_gram1977_run0 := by decide +kernel

private def box27686_29_gram1977_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1977_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69675))).map Grid.toRows)
private def box27686_29_gram1977_run32 : Option (Grid 12) := box27686_29_gram1977_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1977_run32_eq : (box27686_29_gram1977_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69675)) = box27686_29_gram1977_run32 := by decide +kernel

private theorem box27686_29_gram1977_run : box27686_29_gram1975_right.bind (run row27686Orientation.signs 36 0x86b996b898b696758675978385739753984387a1867153719541762184a021a043a761a5a67587a38193a0738073a6539143a072635275a154a1a4715471a37153714371a2717031) = box27686_29_gram1977_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x86b996b898b696758675978385739753984387a1867153719541762184a021a043a761a5a67587a38193a0738073a6539143a072635275a154a1a4715471a37153714371a2717031 box27686_29_gram1977_run0_eq (box27686_29_gram1977_run32_eq)

def box27686_29_gram1977 : Tree 12 := .close 36 0x86b996b898b696758675978385739753984387a1867153719541762184a021a043a761a5a67587a38193a0738073a6539143a072635275a154a1a4715471a37153714371a2717031
private theorem box27686_29_gram1977_checked : box27686_29_gram1977.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1975_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1977_run (by decide +kernel)

def box27686_29_gram1975 : Tree 12 := .split 21 0x765363529840637284a052738073765363726152537143a787a3a2735273a073765375a184a1a471a371 1 7 (-45873244227345) box27686_29_gram1976 box27686_29_gram1977
private theorem box27686_29_gram1975_checked : box27686_29_gram1975.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1974_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1975_run box27686_29_gram1975_left_eq box27686_29_gram1975_right_eq box27686_29_gram1976_checked box27686_29_gram1977_checked

private def box27686_29_gram1978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1974_right.bind (run row27686Orientation.signs 21 0x61a5a653765363529840637284a0849352738073765363725371403143a7a073765387a175a1a471a371))).map Grid.toRows)
private def box27686_29_gram1978_run0 : Option (Grid 12) := box27686_29_gram1978_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1978_run0_eq : (box27686_29_gram1974_right.bind (run row27686Orientation.signs 21 0x61a5a653765363529840637284a0849352738073765363725371403143a7a073765387a175a1a471a371)) = box27686_29_gram1978_run0 := by decide +kernel

private theorem box27686_29_gram1978_run : box27686_29_gram1974_right.bind (run row27686Orientation.signs 21 0x61a5a653765363529840637284a0849352738073765363725371403143a7a073765387a175a1a471a371) = box27686_29_gram1978_run0 :=
  box27686_29_gram1978_run0_eq

private def box27686_29_gram1978_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1978_run0 0 0 1 7 (-45873244227345) false).map Grid.toRows)
private def box27686_29_gram1978_left : Option (Grid 12) := box27686_29_gram1978_leftRows.map Grid.ofRows
private theorem box27686_29_gram1978_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1978_run0 0 0 1 7 (-45873244227345) false = box27686_29_gram1978_left := by decide +kernel

private def box27686_29_gram1978_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1978_run0 0 0 1 7 (-45873244227345) true).map Grid.toRows)
private def box27686_29_gram1978_right : Option (Grid 12) := box27686_29_gram1978_rightRows.map Grid.ofRows
private theorem box27686_29_gram1978_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1978_run0 0 0 1 7 (-45873244227345) true = box27686_29_gram1978_right := by decide +kernel

private def box27686_29_gram1979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1978_left.bind (run row27686Orientation.signs 24 0x98b69675867597838573984353719541762184a021a0617587a3a273a0739143763275a1a4715471a371637143717031))).map Grid.toRows)
private def box27686_29_gram1979_run0 : Option (Grid 12) := box27686_29_gram1979_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1979_run0_eq : (box27686_29_gram1978_left.bind (run row27686Orientation.signs 24 0x98b69675867597838573984353719541762184a021a0617587a3a273a0739143763275a1a4715471a371637143717031)) = box27686_29_gram1979_run0 := by decide +kernel

private theorem box27686_29_gram1979_run : box27686_29_gram1978_left.bind (run row27686Orientation.signs 24 0x98b69675867597838573984353719541762184a021a0617587a3a273a0739143763275a1a4715471a371637143717031) = box27686_29_gram1979_run0 :=
  box27686_29_gram1979_run0_eq

def box27686_29_gram1979 : Tree 12 := .close 24 0x98b69675867597838573984353719541762184a021a0617587a3a273a0739143763275a1a4715471a371637143717031
private theorem box27686_29_gram1979_checked : box27686_29_gram1979.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1978_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1979_run (by decide +kernel)

private def box27686_29_gram1980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1978_right.bind (run row27686Orientation.signs 27 0x86b996b898b696758675978385739843537195418621762184a082a021a061a587a3a273a073a653914375a15471a371537143717031))).map Grid.toRows)
private def box27686_29_gram1980_run0 : Option (Grid 12) := box27686_29_gram1980_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1980_run0_eq : (box27686_29_gram1978_right.bind (run row27686Orientation.signs 27 0x86b996b898b696758675978385739843537195418621762184a082a021a061a587a3a273a073a653914375a15471a371537143717031)) = box27686_29_gram1980_run0 := by decide +kernel

private theorem box27686_29_gram1980_run : box27686_29_gram1978_right.bind (run row27686Orientation.signs 27 0x86b996b898b696758675978385739843537195418621762184a082a021a061a587a3a273a073a653914375a15471a371537143717031) = box27686_29_gram1980_run0 :=
  box27686_29_gram1980_run0_eq

def box27686_29_gram1980 : Tree 12 := .close 27 0x86b996b898b696758675978385739843537195418621762184a082a021a061a587a3a273a073a653914375a15471a371537143717031
private theorem box27686_29_gram1980_checked : box27686_29_gram1980.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1978_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1980_run (by decide +kernel)

def box27686_29_gram1978 : Tree 12 := .split 21 0x61a5a653765363529840637284a0849352738073765363725371403143a7a073765387a175a1a471a371 1 7 (-45873244227345) box27686_29_gram1979 box27686_29_gram1980
private theorem box27686_29_gram1978_checked : box27686_29_gram1978.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1974_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1978_run box27686_29_gram1978_left_eq box27686_29_gram1978_right_eq box27686_29_gram1979_checked box27686_29_gram1980_checked

def box27686_29_gram1974 : Tree 12 := .split 7 0x6372765363722173327053717031 1 10 (102453057852047) box27686_29_gram1975 box27686_29_gram1978
private theorem box27686_29_gram1974_checked : box27686_29_gram1974.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1973_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1974_run box27686_29_gram1974_left_eq box27686_29_gram1974_right_eq box27686_29_gram1975_checked box27686_29_gram1978_checked

private def box27686_29_gram1981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1973_right.bind (run row27686Orientation.signs 8 0x21733270a2735073a072a37132717031))).map Grid.toRows)
private def box27686_29_gram1981_run0 : Option (Grid 12) := box27686_29_gram1981_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1981_run0_eq : (box27686_29_gram1973_right.bind (run row27686Orientation.signs 8 0x21733270a2735073a072a37132717031)) = box27686_29_gram1981_run0 := by decide +kernel

private theorem box27686_29_gram1981_run : box27686_29_gram1973_right.bind (run row27686Orientation.signs 8 0x21733270a2735073a072a37132717031) = box27686_29_gram1981_run0 :=
  box27686_29_gram1981_run0_eq

private def box27686_29_gram1981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1981_run0 0 0 1 10 (102453057852047) false).map Grid.toRows)
private def box27686_29_gram1981_left : Option (Grid 12) := box27686_29_gram1981_leftRows.map Grid.ofRows
private theorem box27686_29_gram1981_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1981_run0 0 0 1 10 (102453057852047) false = box27686_29_gram1981_left := by decide +kernel

private def box27686_29_gram1981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1981_run0 0 0 1 10 (102453057852047) true).map Grid.toRows)
private def box27686_29_gram1981_right : Option (Grid 12) := box27686_29_gram1981_rightRows.map Grid.ofRows
private theorem box27686_29_gram1981_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1981_run0 0 0 1 10 (102453057852047) true = box27686_29_gram1981_right := by decide +kernel

private def box27686_29_gram1982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1981_left.bind (run row27686Orientation.signs 32 0x63727653637276536372765363727653637221a076536372a27121a09840a271503184a021a08493527380735371a271403121a043a787a3a0737653637275a1a471a371a271))).map Grid.toRows)
private def box27686_29_gram1982_run0 : Option (Grid 12) := box27686_29_gram1982_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1982_run0_eq : (box27686_29_gram1981_left.bind (run row27686Orientation.signs 32 0x63727653637276536372765363727653637221a076536372a27121a09840a271503184a021a08493527380735371a271403121a043a787a3a0737653637275a1a471a371a271)) = box27686_29_gram1982_run0 := by decide +kernel

private def box27686_29_gram1982_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1982_run0.bind (run row27686Orientation.signs 3 0x637276536372))).map Grid.toRows)
private def box27686_29_gram1982_run32 : Option (Grid 12) := box27686_29_gram1982_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1982_run32_eq : (box27686_29_gram1982_run0.bind (run row27686Orientation.signs 3 0x637276536372)) = box27686_29_gram1982_run32 := by decide +kernel

private theorem box27686_29_gram1982_run : box27686_29_gram1981_left.bind (run row27686Orientation.signs 35 0x63727653637276536372765363727653637221a076536372a27121a09840a271503184a021a08493527380735371a271403121a043a787a3a0737653637275a1a471a371a271) = box27686_29_gram1982_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x63727653637276536372765363727653637221a076536372a27121a09840a271503184a021a08493527380735371a271403121a043a787a3a0737653637275a1a471a371a271 box27686_29_gram1982_run0_eq (box27686_29_gram1982_run32_eq)

private def box27686_29_gram1982_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1982_run32 0 0 1 7 (-45873244227345) false).map Grid.toRows)
private def box27686_29_gram1982_left : Option (Grid 12) := box27686_29_gram1982_leftRows.map Grid.ofRows
private theorem box27686_29_gram1982_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1982_run32 0 0 1 7 (-45873244227345) false = box27686_29_gram1982_left := by decide +kernel

private def box27686_29_gram1982_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1982_run32 0 0 1 7 (-45873244227345) true).map Grid.toRows)
private def box27686_29_gram1982_right : Option (Grid 12) := box27686_29_gram1982_rightRows.map Grid.ofRows
private theorem box27686_29_gram1982_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1982_run32 0 0 1 7 (-45873244227345) true = box27686_29_gram1982_right := by decide +kernel

private def box27686_29_gram1983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1982_left.bind (run row27686Orientation.signs 32 0x86b996b8967586759783867385739753984387a185a195418541762184a021a043a761a5a6758193a073a6539143635275a1a4715471a371637153714371a271527132717031))).map Grid.toRows)
private def box27686_29_gram1983_run0 : Option (Grid 12) := box27686_29_gram1983_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1983_run0_eq : (box27686_29_gram1982_left.bind (run row27686Orientation.signs 32 0x86b996b8967586759783867385739753984387a185a195418541762184a021a043a761a5a6758193a073a6539143635275a1a4715471a371637153714371a271527132717031)) = box27686_29_gram1983_run0 := by decide +kernel

private def box27686_29_gram1983_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1983_run0.bind (run row27686Orientation.signs 3 0x86b996b89675))).map Grid.toRows)
private def box27686_29_gram1983_run32 : Option (Grid 12) := box27686_29_gram1983_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1983_run32_eq : (box27686_29_gram1983_run0.bind (run row27686Orientation.signs 3 0x86b996b89675)) = box27686_29_gram1983_run32 := by decide +kernel

private theorem box27686_29_gram1983_run : box27686_29_gram1982_left.bind (run row27686Orientation.signs 35 0x86b996b8967586759783867385739753984387a185a195418541762184a021a043a761a5a6758193a073a6539143635275a1a4715471a371637153714371a271527132717031) = box27686_29_gram1983_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x86b996b8967586759783867385739753984387a185a195418541762184a021a043a761a5a6758193a073a6539143635275a1a4715471a371637153714371a271527132717031 box27686_29_gram1983_run0_eq (box27686_29_gram1983_run32_eq)

def box27686_29_gram1983 : Tree 12 := .close 35 0x86b996b8967586759783867385739753984387a185a195418541762184a021a043a761a5a6758193a073a6539143635275a1a4715471a371637153714371a271527132717031
private theorem box27686_29_gram1983_checked : box27686_29_gram1983.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1982_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1983_run (by decide +kernel)

private def box27686_29_gram1984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1982_right.bind (run row27686Orientation.signs 32 0x8621618086b960a996b89675617581939783867382738073975398436352763252a163715371954184a032a021a063703270a94043a761a5a675607587a3a9835273a073807376539143a072607275a154a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_29_gram1984_run0 : Option (Grid 12) := box27686_29_gram1984_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1984_run0_eq : (box27686_29_gram1982_right.bind (run row27686Orientation.signs 32 0x8621618086b960a996b89675617581939783867382738073975398436352763252a163715371954184a032a021a063703270a94043a761a5a675607587a3a9835273a073807376539143a072607275a154a1a4715471a371537143717031)) = box27686_29_gram1984_run0 := by decide +kernel

private def box27686_29_gram1984_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1984_run0.bind (run row27686Orientation.signs 15 0x8621618086b960a996b89675617581939783867382738073975398436352))).map Grid.toRows)
private def box27686_29_gram1984_run32 : Option (Grid 12) := box27686_29_gram1984_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1984_run32_eq : (box27686_29_gram1984_run0.bind (run row27686Orientation.signs 15 0x8621618086b960a996b89675617581939783867382738073975398436352)) = box27686_29_gram1984_run32 := by decide +kernel

private theorem box27686_29_gram1984_run : box27686_29_gram1982_right.bind (run row27686Orientation.signs 47 0x8621618086b960a996b89675617581939783867382738073975398436352763252a163715371954184a032a021a063703270a94043a761a5a675607587a3a9835273a073807376539143a072607275a154a1a4715471a371537143717031) = box27686_29_gram1984_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x8621618086b960a996b89675617581939783867382738073975398436352763252a163715371954184a032a021a063703270a94043a761a5a675607587a3a9835273a073807376539143a072607275a154a1a4715471a371537143717031 box27686_29_gram1984_run0_eq (box27686_29_gram1984_run32_eq)

def box27686_29_gram1984 : Tree 12 := .close 47 0x8621618086b960a996b89675617581939783867382738073975398436352763252a163715371954184a032a021a063703270a94043a761a5a675607587a3a9835273a073807376539143a072607275a154a1a4715471a371537143717031
private theorem box27686_29_gram1984_checked : box27686_29_gram1984.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1982_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1984_run (by decide +kernel)

def box27686_29_gram1982 : Tree 12 := .split 35 0x63727653637276536372765363727653637221a076536372a27121a09840a271503184a021a08493527380735371a271403121a043a787a3a0737653637275a1a471a371a271 1 7 (-45873244227345) box27686_29_gram1983 box27686_29_gram1984
private theorem box27686_29_gram1982_checked : box27686_29_gram1982.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1981_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1982_run box27686_29_gram1982_left_eq box27686_29_gram1982_right_eq box27686_29_gram1983_checked box27686_29_gram1984_checked

private def box27686_29_gram1985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1981_right.bind (run row27686Orientation.signs 17 0x21a098407653637284a084935341403143a7a073807387a175a154a1a471a371a271))).map Grid.toRows)
private def box27686_29_gram1985_run0 : Option (Grid 12) := box27686_29_gram1985_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1985_run0_eq : (box27686_29_gram1981_right.bind (run row27686Orientation.signs 17 0x21a098407653637284a084935341403143a7a073807387a175a154a1a471a371a271)) = box27686_29_gram1985_run0 := by decide +kernel

private theorem box27686_29_gram1985_run : box27686_29_gram1981_right.bind (run row27686Orientation.signs 17 0x21a098407653637284a084935341403143a7a073807387a175a154a1a471a371a271) = box27686_29_gram1985_run0 :=
  box27686_29_gram1985_run0_eq

private def box27686_29_gram1985_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1985_run0 0 0 1 7 (-45873244227345) false).map Grid.toRows)
private def box27686_29_gram1985_left : Option (Grid 12) := box27686_29_gram1985_leftRows.map Grid.ofRows
private theorem box27686_29_gram1985_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1985_run0 0 0 1 7 (-45873244227345) false = box27686_29_gram1985_left := by decide +kernel

private def box27686_29_gram1985_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1985_run0 0 0 1 7 (-45873244227345) true).map Grid.toRows)
private def box27686_29_gram1985_right : Option (Grid 12) := box27686_29_gram1985_rightRows.map Grid.ofRows
private theorem box27686_29_gram1985_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1985_run0 0 0 1 7 (-45873244227345) true = box27686_29_gram1985_right := by decide +kernel

private def box27686_29_gram1986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1985_left.bind (run row27686Orientation.signs 32 0x762121a07680618086b960a996b89675617597838673817380739753a6539843904363526152763287a152a195715371a2715271954184a021a063703270a94043a7a67560758193a983a07380735073765391436372a072607287a175a154a1a4715471a371637153714371a27132717031))).map Grid.toRows)
private def box27686_29_gram1986_run0 : Option (Grid 12) := box27686_29_gram1986_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1986_run0_eq : (box27686_29_gram1985_left.bind (run row27686Orientation.signs 32 0x762121a07680618086b960a996b89675617597838673817380739753a6539843904363526152763287a152a195715371a2715271954184a021a063703270a94043a7a67560758193a983a07380735073765391436372a072607287a175a154a1a4715471a371637153714371a27132717031)) = box27686_29_gram1986_run0 := by decide +kernel

private def box27686_29_gram1986_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1986_run0.bind (run row27686Orientation.signs 25 0x762121a07680618086b960a996b89675617597838673817380739753a6539843904363526152763287a152a195715371a271))).map Grid.toRows)
private def box27686_29_gram1986_run32 : Option (Grid 12) := box27686_29_gram1986_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1986_run32_eq : (box27686_29_gram1986_run0.bind (run row27686Orientation.signs 25 0x762121a07680618086b960a996b89675617597838673817380739753a6539843904363526152763287a152a195715371a271)) = box27686_29_gram1986_run32 := by decide +kernel

private theorem box27686_29_gram1986_run : box27686_29_gram1985_left.bind (run row27686Orientation.signs 57 0x762121a07680618086b960a996b89675617597838673817380739753a6539843904363526152763287a152a195715371a2715271954184a021a063703270a94043a7a67560758193a983a07380735073765391436372a072607287a175a154a1a4715471a371637153714371a27132717031) = box27686_29_gram1986_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x762121a07680618086b960a996b89675617597838673817380739753a6539843904363526152763287a152a195715371a2715271954184a021a063703270a94043a7a67560758193a983a07380735073765391436372a072607287a175a154a1a4715471a371637153714371a27132717031 box27686_29_gram1986_run0_eq (box27686_29_gram1986_run32_eq)

def box27686_29_gram1986 : Tree 12 := .close 57 0x762121a07680618086b960a996b89675617597838673817380739753a6539843904363526152763287a152a195715371a2715271954184a021a063703270a94043a7a67560758193a983a07380735073765391436372a072607287a175a154a1a4715471a371637153714371a27132717031
private theorem box27686_29_gram1986_checked : box27686_29_gram1986.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1985_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1986_run (by decide +kernel)

private def box27686_29_gram1987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1985_right.bind (run row27686Orientation.signs 32 0x826121a086b996b8967586756175819397838673857382738173984391437632a271954184a021a06370327043a732a787a3a0738073765391436372a072607275a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_29_gram1987_run0 : Option (Grid 12) := box27686_29_gram1987_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1987_run0_eq : (box27686_29_gram1985_right.bind (run row27686Orientation.signs 32 0x826121a086b996b8967586756175819397838673857382738173984391437632a271954184a021a06370327043a732a787a3a0738073765391436372a072607275a1a4715471a3716371537143717031)) = box27686_29_gram1987_run0 := by decide +kernel

private def box27686_29_gram1987_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1987_run0.bind (run row27686Orientation.signs 8 0x826121a086b996b89675867561758193))).map Grid.toRows)
private def box27686_29_gram1987_run32 : Option (Grid 12) := box27686_29_gram1987_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1987_run32_eq : (box27686_29_gram1987_run0.bind (run row27686Orientation.signs 8 0x826121a086b996b89675867561758193)) = box27686_29_gram1987_run32 := by decide +kernel

private theorem box27686_29_gram1987_run : box27686_29_gram1985_right.bind (run row27686Orientation.signs 40 0x826121a086b996b8967586756175819397838673857382738173984391437632a271954184a021a06370327043a732a787a3a0738073765391436372a072607275a1a4715471a3716371537143717031) = box27686_29_gram1987_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x826121a086b996b8967586756175819397838673857382738173984391437632a271954184a021a06370327043a732a787a3a0738073765391436372a072607275a1a4715471a3716371537143717031 box27686_29_gram1987_run0_eq (box27686_29_gram1987_run32_eq)

def box27686_29_gram1987 : Tree 12 := .close 40 0x826121a086b996b8967586756175819397838673857382738173984391437632a271954184a021a06370327043a732a787a3a0738073765391436372a072607275a1a4715471a3716371537143717031
private theorem box27686_29_gram1987_checked : box27686_29_gram1987.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1985_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1987_run (by decide +kernel)

def box27686_29_gram1985 : Tree 12 := .split 17 0x21a098407653637284a084935341403143a7a073807387a175a154a1a471a371a271 1 7 (-45873244227345) box27686_29_gram1986 box27686_29_gram1987
private theorem box27686_29_gram1985_checked : box27686_29_gram1985.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1981_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1985_run box27686_29_gram1985_left_eq box27686_29_gram1985_right_eq box27686_29_gram1986_checked box27686_29_gram1987_checked

def box27686_29_gram1981 : Tree 12 := .split 8 0x21733270a2735073a072a37132717031 1 10 (102453057852047) box27686_29_gram1982 box27686_29_gram1985
private theorem box27686_29_gram1981_checked : box27686_29_gram1981.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1973_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1981_run box27686_29_gram1981_left_eq box27686_29_gram1981_right_eq box27686_29_gram1982_checked box27686_29_gram1985_checked

def box27686_29_gram1973 : Tree 12 := .split 1 0x75a1 3 7 (97735383607242) box27686_29_gram1974 box27686_29_gram1981
private theorem box27686_29_gram1973_checked : box27686_29_gram1973.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1972_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1973_run box27686_29_gram1973_left_eq box27686_29_gram1973_right_eq box27686_29_gram1974_checked box27686_29_gram1981_checked

private def box27686_29_gram1988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1972_right.bind (run row27686Orientation.signs 2 0x75a18471))).map Grid.toRows)
private def box27686_29_gram1988_run0 : Option (Grid 12) := box27686_29_gram1988_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1988_run0_eq : (box27686_29_gram1972_right.bind (run row27686Orientation.signs 2 0x75a18471)) = box27686_29_gram1988_run0 := by decide +kernel

private theorem box27686_29_gram1988_run : box27686_29_gram1972_right.bind (run row27686Orientation.signs 2 0x75a18471) = box27686_29_gram1988_run0 :=
  box27686_29_gram1988_run0_eq

private def box27686_29_gram1988_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1988_run0 0 0 3 7 (97735383607242) false).map Grid.toRows)
private def box27686_29_gram1988_left : Option (Grid 12) := box27686_29_gram1988_leftRows.map Grid.ofRows
private theorem box27686_29_gram1988_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1988_run0 0 0 3 7 (97735383607242) false = box27686_29_gram1988_left := by decide +kernel

private def box27686_29_gram1988_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1988_run0 0 0 3 7 (97735383607242) true).map Grid.toRows)
private def box27686_29_gram1988_right : Option (Grid 12) := box27686_29_gram1988_rightRows.map Grid.ofRows
private theorem box27686_29_gram1988_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1988_run0 0 0 3 7 (97735383607242) true = box27686_29_gram1988_right := by decide +kernel

private def box27686_29_gram1989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1988_left.bind (run row27686Orientation.signs 10 0x6372765363727653637221733270a07253717031))).map Grid.toRows)
private def box27686_29_gram1989_run0 : Option (Grid 12) := box27686_29_gram1989_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1989_run0_eq : (box27686_29_gram1988_left.bind (run row27686Orientation.signs 10 0x6372765363727653637221733270a07253717031)) = box27686_29_gram1989_run0 := by decide +kernel

private theorem box27686_29_gram1989_run : box27686_29_gram1988_left.bind (run row27686Orientation.signs 10 0x6372765363727653637221733270a07253717031) = box27686_29_gram1989_run0 :=
  box27686_29_gram1989_run0_eq

private def box27686_29_gram1989_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1989_run0 0 0 1 10 (102453057852047) false).map Grid.toRows)
private def box27686_29_gram1989_left : Option (Grid 12) := box27686_29_gram1989_leftRows.map Grid.ofRows
private theorem box27686_29_gram1989_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1989_run0 0 0 1 10 (102453057852047) false = box27686_29_gram1989_left := by decide +kernel

private def box27686_29_gram1989_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1989_run0 0 0 1 10 (102453057852047) true).map Grid.toRows)
private def box27686_29_gram1989_right : Option (Grid 12) := box27686_29_gram1989_rightRows.map Grid.ofRows
private theorem box27686_29_gram1989_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1989_run0 0 0 1 10 (102453057852047) true = box27686_29_gram1989_right := by decide +kernel

private def box27686_29_gram1990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1989_left.bind (run row27686Orientation.signs 32 0x826186b996b898b69671867186b996b898b6617596718671762196b861758671762161758173975395417621983061a597838073a6537653914363525371983043a787a382735273807387a175a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram1990_run0 : Option (Grid 12) := box27686_29_gram1990_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1990_run0_eq : (box27686_29_gram1989_left.bind (run row27686Orientation.signs 32 0x826186b996b898b69671867186b996b898b6617596718671762196b861758671762161758173975395417621983061a597838073a6537653914363525371983043a787a382735273807387a175a154a1a471a371)) = box27686_29_gram1990_run0 := by decide +kernel

private def box27686_29_gram1990_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1990_run0.bind (run row27686Orientation.signs 10 0x826186b996b898b69671867186b996b898b66175))).map Grid.toRows)
private def box27686_29_gram1990_run32 : Option (Grid 12) := box27686_29_gram1990_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1990_run32_eq : (box27686_29_gram1990_run0.bind (run row27686Orientation.signs 10 0x826186b996b898b69671867186b996b898b66175)) = box27686_29_gram1990_run32 := by decide +kernel

private theorem box27686_29_gram1990_run : box27686_29_gram1989_left.bind (run row27686Orientation.signs 42 0x826186b996b898b69671867186b996b898b6617596718671762196b861758671762161758173975395417621983061a597838073a6537653914363525371983043a787a382735273807387a175a154a1a471a371) = box27686_29_gram1990_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x826186b996b898b69671867186b996b898b6617596718671762196b861758671762161758173975395417621983061a597838073a6537653914363525371983043a787a382735273807387a175a154a1a471a371 box27686_29_gram1990_run0_eq (box27686_29_gram1990_run32_eq)

def box27686_29_gram1990 : Tree 12 := .close 42 0x826186b996b898b69671867186b996b898b6617596718671762196b861758671762161758173975395417621983061a597838073a6537653914363525371983043a787a382735273807387a175a154a1a471a371
private theorem box27686_29_gram1990_checked : box27686_29_gram1990.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1989_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1990_run (by decide +kernel)

private def box27686_29_gram1991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1989_right.bind (run row27686Orientation.signs 32 0x608280726072768160818671826186b996b898b6617596718671762196b86175817387a186717621984061759783817397539541762184a0983061a582738073a6537653914363525371405143a787a35273a073507375a154a150a1a471a371))).map Grid.toRows)
private def box27686_29_gram1991_run0 : Option (Grid 12) := box27686_29_gram1991_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1991_run0_eq : (box27686_29_gram1989_right.bind (run row27686Orientation.signs 32 0x608280726072768160818671826186b996b898b6617596718671762196b86175817387a186717621984061759783817397539541762184a0983061a582738073a6537653914363525371405143a787a35273a073507375a154a150a1a471a371)) = box27686_29_gram1991_run0 := by decide +kernel

private def box27686_29_gram1991_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1991_run0.bind (run row27686Orientation.signs 16 0x608280726072768160818671826186b996b898b6617596718671762196b86175))).map Grid.toRows)
private def box27686_29_gram1991_run32 : Option (Grid 12) := box27686_29_gram1991_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1991_run32_eq : (box27686_29_gram1991_run0.bind (run row27686Orientation.signs 16 0x608280726072768160818671826186b996b898b6617596718671762196b86175)) = box27686_29_gram1991_run32 := by decide +kernel

private theorem box27686_29_gram1991_run : box27686_29_gram1989_right.bind (run row27686Orientation.signs 48 0x608280726072768160818671826186b996b898b6617596718671762196b86175817387a186717621984061759783817397539541762184a0983061a582738073a6537653914363525371405143a787a35273a073507375a154a150a1a471a371) = box27686_29_gram1991_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x608280726072768160818671826186b996b898b6617596718671762196b86175817387a186717621984061759783817397539541762184a0983061a582738073a6537653914363525371405143a787a35273a073507375a154a150a1a471a371 box27686_29_gram1991_run0_eq (box27686_29_gram1991_run32_eq)

def box27686_29_gram1991 : Tree 12 := .close 48 0x608280726072768160818671826186b996b898b6617596718671762196b86175817387a186717621984061759783817397539541762184a0983061a582738073a6537653914363525371405143a787a35273a073507375a154a150a1a471a371
private theorem box27686_29_gram1991_checked : box27686_29_gram1991.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1989_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1991_run (by decide +kernel)

def box27686_29_gram1989 : Tree 12 := .split 10 0x6372765363727653637221733270a07253717031 1 10 (102453057852047) box27686_29_gram1990 box27686_29_gram1991
private theorem box27686_29_gram1989_checked : box27686_29_gram1989.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1988_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1989_run box27686_29_gram1989_left_eq box27686_29_gram1989_right_eq box27686_29_gram1990_checked box27686_29_gram1991_checked

private def box27686_29_gram1992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1988_right.bind (run row27686Orientation.signs 6 0x7653637221733270a0727031))).map Grid.toRows)
private def box27686_29_gram1992_run0 : Option (Grid 12) := box27686_29_gram1992_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1992_run0_eq : (box27686_29_gram1988_right.bind (run row27686Orientation.signs 6 0x7653637221733270a0727031)) = box27686_29_gram1992_run0 := by decide +kernel

private theorem box27686_29_gram1992_run : box27686_29_gram1988_right.bind (run row27686Orientation.signs 6 0x7653637221733270a0727031) = box27686_29_gram1992_run0 :=
  box27686_29_gram1992_run0_eq

private def box27686_29_gram1992_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1992_run0 0 0 1 10 (102453057852047) false).map Grid.toRows)
private def box27686_29_gram1992_left : Option (Grid 12) := box27686_29_gram1992_leftRows.map Grid.ofRows
private theorem box27686_29_gram1992_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1992_run0 0 0 1 10 (102453057852047) false = box27686_29_gram1992_left := by decide +kernel

private def box27686_29_gram1992_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1992_run0 0 0 1 10 (102453057852047) true).map Grid.toRows)
private def box27686_29_gram1992_right : Option (Grid 12) := box27686_29_gram1992_rightRows.map Grid.ofRows
private theorem box27686_29_gram1992_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1992_run0 0 0 1 10 (102453057852047) true = box27686_29_gram1992_right := by decide +kernel

private def box27686_29_gram1993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1992_left.bind (run row27686Orientation.signs 32 0x6082607276816081826186b996b898b6617596718671762196b86175867176216175762161a5a65376536352637298309783827352738073765391436372537121a0983043a787a3a273a07380737653637287a175a1a471a371))).map Grid.toRows)
private def box27686_29_gram1993_run0 : Option (Grid 12) := box27686_29_gram1993_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1993_run0_eq : (box27686_29_gram1992_left.bind (run row27686Orientation.signs 32 0x6082607276816081826186b996b898b6617596718671762196b86175867176216175762161a5a65376536352637298309783827352738073765391436372537121a0983043a787a3a273a07380737653637287a175a1a471a371)) = box27686_29_gram1993_run0 := by decide +kernel

private def box27686_29_gram1993_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1993_run0.bind (run row27686Orientation.signs 13 0x6082607276816081826186b996b898b6617596718671762196b8))).map Grid.toRows)
private def box27686_29_gram1993_run32 : Option (Grid 12) := box27686_29_gram1993_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1993_run32_eq : (box27686_29_gram1993_run0.bind (run row27686Orientation.signs 13 0x6082607276816081826186b996b898b6617596718671762196b8)) = box27686_29_gram1993_run32 := by decide +kernel

private theorem box27686_29_gram1993_run : box27686_29_gram1992_left.bind (run row27686Orientation.signs 45 0x6082607276816081826186b996b898b6617596718671762196b86175867176216175762161a5a65376536352637298309783827352738073765391436372537121a0983043a787a3a273a07380737653637287a175a1a471a371) = box27686_29_gram1993_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x6082607276816081826186b996b898b6617596718671762196b86175867176216175762161a5a65376536352637298309783827352738073765391436372537121a0983043a787a3a273a07380737653637287a175a1a471a371 box27686_29_gram1993_run0_eq (box27686_29_gram1993_run32_eq)

def box27686_29_gram1993 : Tree 12 := .close 45 0x6082607276816081826186b996b898b6617596718671762196b86175867176216175762161a5a65376536352637298309783827352738073765391436372537121a0983043a787a3a273a07380737653637287a175a1a471a371
private theorem box27686_29_gram1993_checked : box27686_29_gram1993.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1992_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1993_run (by decide +kernel)

private def box27686_29_gram1994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1992_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762186b996b896756175867176216175762161a59753a65376536352954121a097409830a27352738073914363725371405143a732a787a3a07350737653637275a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram1994_run0 : Option (Grid 12) := box27686_29_gram1994_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1994_run0_eq : (box27686_29_gram1992_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762186b996b896756175867176216175762161a59753a65376536352954121a097409830a27352738073914363725371405143a732a787a3a07350737653637275a154a1a471a371)) = box27686_29_gram1994_run0 := by decide +kernel

private def box27686_29_gram1994_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1994_run0.bind (run row27686Orientation.signs 9 0x86b996b898b696718671762186b996b89675))).map Grid.toRows)
private def box27686_29_gram1994_run32 : Option (Grid 12) := box27686_29_gram1994_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1994_run32_eq : (box27686_29_gram1994_run0.bind (run row27686Orientation.signs 9 0x86b996b898b696718671762186b996b89675)) = box27686_29_gram1994_run32 := by decide +kernel

private theorem box27686_29_gram1994_run : box27686_29_gram1992_right.bind (run row27686Orientation.signs 41 0x86b996b898b696718671762186b996b896756175867176216175762161a59753a65376536352954121a097409830a27352738073914363725371405143a732a787a3a07350737653637275a154a1a471a371) = box27686_29_gram1994_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x86b996b898b696718671762186b996b896756175867176216175762161a59753a65376536352954121a097409830a27352738073914363725371405143a732a787a3a07350737653637275a154a1a471a371 box27686_29_gram1994_run0_eq (box27686_29_gram1994_run32_eq)

def box27686_29_gram1994 : Tree 12 := .close 41 0x86b996b898b696718671762186b996b896756175867176216175762161a59753a65376536352954121a097409830a27352738073914363725371405143a732a787a3a07350737653637275a154a1a471a371
private theorem box27686_29_gram1994_checked : box27686_29_gram1994.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1992_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1994_run (by decide +kernel)

def box27686_29_gram1992 : Tree 12 := .split 6 0x7653637221733270a0727031 1 10 (102453057852047) box27686_29_gram1993 box27686_29_gram1994
private theorem box27686_29_gram1992_checked : box27686_29_gram1992.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1988_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1992_run box27686_29_gram1992_left_eq box27686_29_gram1992_right_eq box27686_29_gram1993_checked box27686_29_gram1994_checked

def box27686_29_gram1988 : Tree 12 := .split 2 0x75a18471 3 7 (97735383607242) box27686_29_gram1989 box27686_29_gram1992
private theorem box27686_29_gram1988_checked : box27686_29_gram1988.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1972_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1988_run box27686_29_gram1988_left_eq box27686_29_gram1988_right_eq box27686_29_gram1989_checked box27686_29_gram1992_checked

def box27686_29_gram1972 : Tree 12 := .split 0 0x0 1 7 (-40357871039510) box27686_29_gram1973 box27686_29_gram1988
theorem box27686_29_gram1972_checked : box27686_29_gram1972.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1971_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1972_run box27686_29_gram1972_left_eq box27686_29_gram1972_right_eq box27686_29_gram1973_checked box27686_29_gram1988_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
