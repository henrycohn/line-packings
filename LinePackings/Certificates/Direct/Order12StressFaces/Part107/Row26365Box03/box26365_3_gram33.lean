module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box03.Bounds

/-! # Gram checks for row 26365 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_3_gram33_run : box26365_3_gram1_right.bind (run row26365Orientation.signs 0 0x0) = box26365_3_gram1_right :=
  run_from_zero row26365Orientation.signs 0 box26365_3_gram1_right

private def box26365_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram1_right 0 0 2 9 (-158156286363845) false).map Grid.toRows)
private def box26365_3_gram33_left : Option (Grid 12) := box26365_3_gram33_leftRows.map Grid.ofRows
private theorem box26365_3_gram33_left_eq : splitChild? row26365Orientation.signs box26365_3_gram1_right 0 0 2 9 (-158156286363845) false = box26365_3_gram33_left := by decide +kernel

private def box26365_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram1_right 0 0 2 9 (-158156286363845) true).map Grid.toRows)
private def box26365_3_gram33_right : Option (Grid 12) := box26365_3_gram33_rightRows.map Grid.ofRows
private theorem box26365_3_gram33_right_eq : splitChild? row26365Orientation.signs box26365_3_gram1_right 0 0 2 9 (-158156286363845) true = box26365_3_gram33_right := by decide +kernel

private theorem box26365_3_gram34_run : box26365_3_gram33_left.bind (run row26365Orientation.signs 0 0x0) = box26365_3_gram33_left :=
  run_from_zero row26365Orientation.signs 0 box26365_3_gram33_left

private def box26365_3_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram33_left 0 0 2 4 (-66044824685999) false).map Grid.toRows)
private def box26365_3_gram34_left : Option (Grid 12) := box26365_3_gram34_leftRows.map Grid.ofRows
private theorem box26365_3_gram34_left_eq : splitChild? row26365Orientation.signs box26365_3_gram33_left 0 0 2 4 (-66044824685999) false = box26365_3_gram34_left := by decide +kernel

private def box26365_3_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram33_left 0 0 2 4 (-66044824685999) true).map Grid.toRows)
private def box26365_3_gram34_right : Option (Grid 12) := box26365_3_gram34_rightRows.map Grid.ofRows
private theorem box26365_3_gram34_right_eq : splitChild? row26365Orientation.signs box26365_3_gram33_left 0 0 2 4 (-66044824685999) true = box26365_3_gram34_right := by decide +kernel

private def box26365_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram34_left.bind (run row26365Orientation.signs 1 0x8462))).map Grid.toRows)
private def box26365_3_gram35_run0 : Option (Grid 12) := box26365_3_gram35_run0Rows.map Grid.ofRows
private theorem box26365_3_gram35_run0_eq : (box26365_3_gram34_left.bind (run row26365Orientation.signs 1 0x8462)) = box26365_3_gram35_run0 := by decide +kernel

private theorem box26365_3_gram35_run : box26365_3_gram34_left.bind (run row26365Orientation.signs 1 0x8462) = box26365_3_gram35_run0 :=
  box26365_3_gram35_run0_eq

private def box26365_3_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram35_run0 0 0 2 9 (-181710956565045) false).map Grid.toRows)
private def box26365_3_gram35_left : Option (Grid 12) := box26365_3_gram35_leftRows.map Grid.ofRows
private theorem box26365_3_gram35_left_eq : splitChild? row26365Orientation.signs box26365_3_gram35_run0 0 0 2 9 (-181710956565045) false = box26365_3_gram35_left := by decide +kernel

private def box26365_3_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram35_run0 0 0 2 9 (-181710956565045) true).map Grid.toRows)
private def box26365_3_gram35_right : Option (Grid 12) := box26365_3_gram35_rightRows.map Grid.ofRows
private theorem box26365_3_gram35_right_eq : splitChild? row26365Orientation.signs box26365_3_gram35_run0 0 0 2 9 (-181710956565045) true = box26365_3_gram35_right := by decide +kernel

private theorem box26365_3_gram36_run : box26365_3_gram35_left.bind (run row26365Orientation.signs 0 0x0) = box26365_3_gram35_left :=
  run_from_zero row26365Orientation.signs 0 box26365_3_gram35_left

private def box26365_3_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram35_left 0 0 2 4 (-88321976841116) false).map Grid.toRows)
private def box26365_3_gram36_left : Option (Grid 12) := box26365_3_gram36_leftRows.map Grid.ofRows
private theorem box26365_3_gram36_left_eq : splitChild? row26365Orientation.signs box26365_3_gram35_left 0 0 2 4 (-88321976841116) false = box26365_3_gram36_left := by decide +kernel

private def box26365_3_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram35_left 0 0 2 4 (-88321976841116) true).map Grid.toRows)
private def box26365_3_gram36_right : Option (Grid 12) := box26365_3_gram36_rightRows.map Grid.ofRows
private theorem box26365_3_gram36_right_eq : splitChild? row26365Orientation.signs box26365_3_gram35_left 0 0 2 4 (-88321976841116) true = box26365_3_gram36_right := by decide +kernel

private def box26365_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram36_left.bind (run row26365Orientation.signs 32 0x658185bab597754265a152a1a861a261a82185215421b980218098408240a186a1659864659352938143b08280425461526132618061a8218460a260216063406120b287a165a0649042604290726072874276427042a264659374929642))).map Grid.toRows)
private def box26365_3_gram37_run0 : Option (Grid 12) := box26365_3_gram37_run0Rows.map Grid.ofRows
private theorem box26365_3_gram37_run0_eq : (box26365_3_gram36_left.bind (run row26365Orientation.signs 32 0x658185bab597754265a152a1a861a261a82185215421b980218098408240a186a1659864659352938143b08280425461526132618061a8218460a260216063406120b287a165a0649042604290726072874276427042a264659374929642)) = box26365_3_gram37_run0 := by decide +kernel

private def box26365_3_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram37_run0.bind (run row26365Orientation.signs 15 0x658185bab597754265a152a1a861a261a82185215421b980218098408240))).map Grid.toRows)
private def box26365_3_gram37_run32 : Option (Grid 12) := box26365_3_gram37_run32Rows.map Grid.ofRows
private theorem box26365_3_gram37_run32_eq : (box26365_3_gram37_run0.bind (run row26365Orientation.signs 15 0x658185bab597754265a152a1a861a261a82185215421b980218098408240)) = box26365_3_gram37_run32 := by decide +kernel

private theorem box26365_3_gram37_run : box26365_3_gram36_left.bind (run row26365Orientation.signs 47 0x658185bab597754265a152a1a861a261a82185215421b980218098408240a186a1659864659352938143b08280425461526132618061a8218460a260216063406120b287a165a0649042604290726072874276427042a264659374929642) = box26365_3_gram37_run32 :=
  run_from_eq row26365Orientation.signs 32 15 0x658185bab597754265a152a1a861a261a82185215421b980218098408240a186a1659864659352938143b08280425461526132618061a8218460a260216063406120b287a165a0649042604290726072874276427042a264659374929642 box26365_3_gram37_run0_eq (box26365_3_gram37_run32_eq)

def box26365_3_gram37 : Tree 12 := .close 47 0x658185bab597754265a152a1a861a261a82185215421b980218098408240a186a1659864659352938143b08280425461526132618061a8218460a260216063406120b287a165a0649042604290726072874276427042a264659374929642
private theorem box26365_3_gram37_checked : box26365_3_gram37.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram36_left = true :=
  Tree.checkToFrom_close_eq box26365_3_gram37_run (by decide +kernel)

private def box26365_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram36_right.bind (run row26365Orientation.signs 6 0x824084308420804384628042))).map Grid.toRows)
private def box26365_3_gram38_run0 : Option (Grid 12) := box26365_3_gram38_run0Rows.map Grid.ofRows
private theorem box26365_3_gram38_run0_eq : (box26365_3_gram36_right.bind (run row26365Orientation.signs 6 0x824084308420804384628042)) = box26365_3_gram38_run0 := by decide +kernel

private theorem box26365_3_gram38_run : box26365_3_gram36_right.bind (run row26365Orientation.signs 6 0x824084308420804384628042) = box26365_3_gram38_run0 :=
  box26365_3_gram38_run0_eq

def box26365_3_gram38 : Tree 12 := .close 6 0x824084308420804384628042
private theorem box26365_3_gram38_checked : box26365_3_gram38.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram36_right = true :=
  Tree.checkToFrom_close_eq box26365_3_gram38_run (by decide +kernel)

def box26365_3_gram36 : Tree 12 := .split 0 0x0 2 4 (-88321976841116) box26365_3_gram37 box26365_3_gram38
private theorem box26365_3_gram36_checked : box26365_3_gram36.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram35_left = true :=
  Tree.checkToFrom_split_eq box26365_3_gram36_run box26365_3_gram36_left_eq box26365_3_gram36_right_eq box26365_3_gram37_checked box26365_3_gram38_checked

private def box26365_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram35_right.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_3_gram39_run0 : Option (Grid 12) := box26365_3_gram39_run0Rows.map Grid.ofRows
private theorem box26365_3_gram39_run0_eq : (box26365_3_gram35_right.bind (run row26365Orientation.signs 1 0x7492)) = box26365_3_gram39_run0 := by decide +kernel

private theorem box26365_3_gram39_run : box26365_3_gram35_right.bind (run row26365Orientation.signs 1 0x7492) = box26365_3_gram39_run0 :=
  box26365_3_gram39_run0_eq

private def box26365_3_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram39_run0 0 0 2 4 (-88321976841116) false).map Grid.toRows)
private def box26365_3_gram39_left : Option (Grid 12) := box26365_3_gram39_leftRows.map Grid.ofRows
private theorem box26365_3_gram39_left_eq : splitChild? row26365Orientation.signs box26365_3_gram39_run0 0 0 2 4 (-88321976841116) false = box26365_3_gram39_left := by decide +kernel

private def box26365_3_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram39_run0 0 0 2 4 (-88321976841116) true).map Grid.toRows)
private def box26365_3_gram39_right : Option (Grid 12) := box26365_3_gram39_rightRows.map Grid.ofRows
private theorem box26365_3_gram39_right_eq : splitChild? row26365Orientation.signs box26365_3_gram39_run0 0 0 2 4 (-88321976841116) true = box26365_3_gram39_right := by decide +kernel

private def box26365_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram39_left.bind (run row26365Orientation.signs 32 0x21b8b297b1a5a165b53265a152a1a261b980328021809840824032408420b287b1a6a186a165329452938143b382b082804265a132618061a8218460a260216087409340634087206120b287a186a165a06480646593a842904260429072607287429642764270423240))).map Grid.toRows)
private def box26365_3_gram40_run0 : Option (Grid 12) := box26365_3_gram40_run0Rows.map Grid.ofRows
private theorem box26365_3_gram40_run0_eq : (box26365_3_gram39_left.bind (run row26365Orientation.signs 32 0x21b8b297b1a5a165b53265a152a1a261b980328021809840824032408420b287b1a6a186a165329452938143b382b082804265a132618061a8218460a260216087409340634087206120b287a186a165a06480646593a842904260429072607287429642764270423240)) = box26365_3_gram40_run0 := by decide +kernel

private def box26365_3_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram40_run0.bind (run row26365Orientation.signs 21 0x21b8b297b1a5a165b53265a152a1a261b980328021809840824032408420b287b1a6a186a16532945293))).map Grid.toRows)
private def box26365_3_gram40_run32 : Option (Grid 12) := box26365_3_gram40_run32Rows.map Grid.ofRows
private theorem box26365_3_gram40_run32_eq : (box26365_3_gram40_run0.bind (run row26365Orientation.signs 21 0x21b8b297b1a5a165b53265a152a1a261b980328021809840824032408420b287b1a6a186a16532945293)) = box26365_3_gram40_run32 := by decide +kernel

private theorem box26365_3_gram40_run : box26365_3_gram39_left.bind (run row26365Orientation.signs 53 0x21b8b297b1a5a165b53265a152a1a261b980328021809840824032408420b287b1a6a186a165329452938143b382b082804265a132618061a8218460a260216087409340634087206120b287a186a165a06480646593a842904260429072607287429642764270423240) = box26365_3_gram40_run32 :=
  run_from_eq row26365Orientation.signs 32 21 0x21b8b297b1a5a165b53265a152a1a261b980328021809840824032408420b287b1a6a186a165329452938143b382b082804265a132618061a8218460a260216087409340634087206120b287a186a165a06480646593a842904260429072607287429642764270423240 box26365_3_gram40_run0_eq (box26365_3_gram40_run32_eq)

def box26365_3_gram40 : Tree 12 := .close 53 0x21b8b297b1a5a165b53265a152a1a261b980328021809840824032408420b287b1a6a186a165329452938143b382b082804265a132618061a8218460a260216087409340634087206120b287a186a165a06480646593a842904260429072607287429642764270423240
private theorem box26365_3_gram40_checked : box26365_3_gram40.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram39_left = true :=
  Tree.checkToFrom_close_eq box26365_3_gram40_run (by decide +kernel)

private def box26365_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram39_right.bind (run row26365Orientation.signs 6 0x824084308420804384628042))).map Grid.toRows)
private def box26365_3_gram41_run0 : Option (Grid 12) := box26365_3_gram41_run0Rows.map Grid.ofRows
private theorem box26365_3_gram41_run0_eq : (box26365_3_gram39_right.bind (run row26365Orientation.signs 6 0x824084308420804384628042)) = box26365_3_gram41_run0 := by decide +kernel

private theorem box26365_3_gram41_run : box26365_3_gram39_right.bind (run row26365Orientation.signs 6 0x824084308420804384628042) = box26365_3_gram41_run0 :=
  box26365_3_gram41_run0_eq

def box26365_3_gram41 : Tree 12 := .close 6 0x824084308420804384628042
private theorem box26365_3_gram41_checked : box26365_3_gram41.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram39_right = true :=
  Tree.checkToFrom_close_eq box26365_3_gram41_run (by decide +kernel)

def box26365_3_gram39 : Tree 12 := .split 1 0x7492 2 4 (-88321976841116) box26365_3_gram40 box26365_3_gram41
private theorem box26365_3_gram39_checked : box26365_3_gram39.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram35_right = true :=
  Tree.checkToFrom_split_eq box26365_3_gram39_run box26365_3_gram39_left_eq box26365_3_gram39_right_eq box26365_3_gram40_checked box26365_3_gram41_checked

def box26365_3_gram35 : Tree 12 := .split 1 0x8462 2 9 (-181710956565045) box26365_3_gram36 box26365_3_gram39
private theorem box26365_3_gram35_checked : box26365_3_gram35.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram34_left = true :=
  Tree.checkToFrom_split_eq box26365_3_gram35_run box26365_3_gram35_left_eq box26365_3_gram35_right_eq box26365_3_gram36_checked box26365_3_gram39_checked

private def box26365_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram34_right.bind (run row26365Orientation.signs 5 0x84308420804384628042))).map Grid.toRows)
private def box26365_3_gram42_run0 : Option (Grid 12) := box26365_3_gram42_run0Rows.map Grid.ofRows
private theorem box26365_3_gram42_run0_eq : (box26365_3_gram34_right.bind (run row26365Orientation.signs 5 0x84308420804384628042)) = box26365_3_gram42_run0 := by decide +kernel

private theorem box26365_3_gram42_run : box26365_3_gram34_right.bind (run row26365Orientation.signs 5 0x84308420804384628042) = box26365_3_gram42_run0 :=
  box26365_3_gram42_run0_eq

def box26365_3_gram42 : Tree 12 := .close 5 0x84308420804384628042
private theorem box26365_3_gram42_checked : box26365_3_gram42.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram34_right = true :=
  Tree.checkToFrom_close_eq box26365_3_gram42_run (by decide +kernel)

def box26365_3_gram34 : Tree 12 := .split 0 0x0 2 4 (-66044824685999) box26365_3_gram35 box26365_3_gram42
private theorem box26365_3_gram34_checked : box26365_3_gram34.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram33_left = true :=
  Tree.checkToFrom_split_eq box26365_3_gram34_run box26365_3_gram34_left_eq box26365_3_gram34_right_eq box26365_3_gram35_checked box26365_3_gram42_checked

private theorem box26365_3_gram43_run : box26365_3_gram33_right.bind (run row26365Orientation.signs 0 0x0) = box26365_3_gram33_right :=
  run_from_zero row26365Orientation.signs 0 box26365_3_gram33_right

private def box26365_3_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram33_right 0 0 2 4 (-66044824685999) false).map Grid.toRows)
private def box26365_3_gram43_left : Option (Grid 12) := box26365_3_gram43_leftRows.map Grid.ofRows
private theorem box26365_3_gram43_left_eq : splitChild? row26365Orientation.signs box26365_3_gram33_right 0 0 2 4 (-66044824685999) false = box26365_3_gram43_left := by decide +kernel

private def box26365_3_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram33_right 0 0 2 4 (-66044824685999) true).map Grid.toRows)
private def box26365_3_gram43_right : Option (Grid 12) := box26365_3_gram43_rightRows.map Grid.ofRows
private theorem box26365_3_gram43_right_eq : splitChild? row26365Orientation.signs box26365_3_gram33_right 0 0 2 4 (-66044824685999) true = box26365_3_gram43_right := by decide +kernel

private def box26365_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram43_left.bind (run row26365Orientation.signs 1 0x3280))).map Grid.toRows)
private def box26365_3_gram44_run0 : Option (Grid 12) := box26365_3_gram44_run0Rows.map Grid.ofRows
private theorem box26365_3_gram44_run0_eq : (box26365_3_gram43_left.bind (run row26365Orientation.signs 1 0x3280)) = box26365_3_gram44_run0 := by decide +kernel

private theorem box26365_3_gram44_run : box26365_3_gram43_left.bind (run row26365Orientation.signs 1 0x3280) = box26365_3_gram44_run0 :=
  box26365_3_gram44_run0_eq

private def box26365_3_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram44_run0 0 0 2 9 (-134601616162645) false).map Grid.toRows)
private def box26365_3_gram44_left : Option (Grid 12) := box26365_3_gram44_leftRows.map Grid.ofRows
private theorem box26365_3_gram44_left_eq : splitChild? row26365Orientation.signs box26365_3_gram44_run0 0 0 2 9 (-134601616162645) false = box26365_3_gram44_left := by decide +kernel

private def box26365_3_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram44_run0 0 0 2 9 (-134601616162645) true).map Grid.toRows)
private def box26365_3_gram44_right : Option (Grid 12) := box26365_3_gram44_rightRows.map Grid.ofRows
private theorem box26365_3_gram44_right_eq : splitChild? row26365Orientation.signs box26365_3_gram44_run0 0 0 2 9 (-134601616162645) true = box26365_3_gram44_right := by decide +kernel

private def box26365_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram44_left.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_3_gram45_run0 : Option (Grid 12) := box26365_3_gram45_run0Rows.map Grid.ofRows
private theorem box26365_3_gram45_run0_eq : (box26365_3_gram44_left.bind (run row26365Orientation.signs 1 0x7492)) = box26365_3_gram45_run0 := by decide +kernel

private theorem box26365_3_gram45_run : box26365_3_gram44_left.bind (run row26365Orientation.signs 1 0x7492) = box26365_3_gram45_run0 :=
  box26365_3_gram45_run0_eq

private def box26365_3_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram45_run0 0 0 2 4 (-88321976841116) false).map Grid.toRows)
private def box26365_3_gram45_left : Option (Grid 12) := box26365_3_gram45_leftRows.map Grid.ofRows
private theorem box26365_3_gram45_left_eq : splitChild? row26365Orientation.signs box26365_3_gram45_run0 0 0 2 4 (-88321976841116) false = box26365_3_gram45_left := by decide +kernel

private def box26365_3_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram45_run0 0 0 2 4 (-88321976841116) true).map Grid.toRows)
private def box26365_3_gram45_right : Option (Grid 12) := box26365_3_gram45_rightRows.map Grid.ofRows
private theorem box26365_3_gram45_right_eq : splitChild? row26365Orientation.signs box26365_3_gram45_run0 0 0 2 4 (-88321976841116) true = box26365_3_gram45_right := by decide +kernel

private def box26365_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram45_left.bind (run row26365Orientation.signs 12 0x904290414290924091309072706276427042749260929642))).map Grid.toRows)
private def box26365_3_gram46_run0 : Option (Grid 12) := box26365_3_gram46_run0Rows.map Grid.ofRows
private theorem box26365_3_gram46_run0_eq : (box26365_3_gram45_left.bind (run row26365Orientation.signs 12 0x904290414290924091309072706276427042749260929642)) = box26365_3_gram46_run0 := by decide +kernel

private theorem box26365_3_gram46_run : box26365_3_gram45_left.bind (run row26365Orientation.signs 12 0x904290414290924091309072706276427042749260929642) = box26365_3_gram46_run0 :=
  box26365_3_gram46_run0_eq

def box26365_3_gram46 : Tree 12 := .close 12 0x904290414290924091309072706276427042749260929642
private theorem box26365_3_gram46_checked : box26365_3_gram46.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram45_left = true :=
  Tree.checkToFrom_close_eq box26365_3_gram46_run (by decide +kernel)

private def box26365_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram45_right.bind (run row26365Orientation.signs 10 0x7064769274927092609290727062964276427042))).map Grid.toRows)
private def box26365_3_gram47_run0 : Option (Grid 12) := box26365_3_gram47_run0Rows.map Grid.ofRows
private theorem box26365_3_gram47_run0_eq : (box26365_3_gram45_right.bind (run row26365Orientation.signs 10 0x7064769274927092609290727062964276427042)) = box26365_3_gram47_run0 := by decide +kernel

private theorem box26365_3_gram47_run : box26365_3_gram45_right.bind (run row26365Orientation.signs 10 0x7064769274927092609290727062964276427042) = box26365_3_gram47_run0 :=
  box26365_3_gram47_run0_eq

def box26365_3_gram47 : Tree 12 := .close 10 0x7064769274927092609290727062964276427042
private theorem box26365_3_gram47_checked : box26365_3_gram47.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram45_right = true :=
  Tree.checkToFrom_close_eq box26365_3_gram47_run (by decide +kernel)

def box26365_3_gram45 : Tree 12 := .split 1 0x7492 2 4 (-88321976841116) box26365_3_gram46 box26365_3_gram47
private theorem box26365_3_gram45_checked : box26365_3_gram45.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram44_left = true :=
  Tree.checkToFrom_split_eq box26365_3_gram45_run box26365_3_gram45_left_eq box26365_3_gram45_right_eq box26365_3_gram46_checked box26365_3_gram47_checked

private def box26365_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram44_right.bind (run row26365Orientation.signs 21 0x904242909072703232403290907270647692739260923290964090727364706476927492609296429042))).map Grid.toRows)
private def box26365_3_gram48_run0 : Option (Grid 12) := box26365_3_gram48_run0Rows.map Grid.ofRows
private theorem box26365_3_gram48_run0_eq : (box26365_3_gram44_right.bind (run row26365Orientation.signs 21 0x904242909072703232403290907270647692739260923290964090727364706476927492609296429042)) = box26365_3_gram48_run0 := by decide +kernel

private theorem box26365_3_gram48_run : box26365_3_gram44_right.bind (run row26365Orientation.signs 21 0x904242909072703232403290907270647692739260923290964090727364706476927492609296429042) = box26365_3_gram48_run0 :=
  box26365_3_gram48_run0_eq

def box26365_3_gram48 : Tree 12 := .close 21 0x904242909072703232403290907270647692739260923290964090727364706476927492609296429042
private theorem box26365_3_gram48_checked : box26365_3_gram48.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram44_right = true :=
  Tree.checkToFrom_close_eq box26365_3_gram48_run (by decide +kernel)

def box26365_3_gram44 : Tree 12 := .split 1 0x3280 2 9 (-134601616162645) box26365_3_gram45 box26365_3_gram48
private theorem box26365_3_gram44_checked : box26365_3_gram44.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram43_left = true :=
  Tree.checkToFrom_split_eq box26365_3_gram44_run box26365_3_gram44_left_eq box26365_3_gram44_right_eq box26365_3_gram45_checked box26365_3_gram48_checked

private def box26365_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram43_right.bind (run row26365Orientation.signs 5 0x84308420804384628042))).map Grid.toRows)
private def box26365_3_gram49_run0 : Option (Grid 12) := box26365_3_gram49_run0Rows.map Grid.ofRows
private theorem box26365_3_gram49_run0_eq : (box26365_3_gram43_right.bind (run row26365Orientation.signs 5 0x84308420804384628042)) = box26365_3_gram49_run0 := by decide +kernel

private theorem box26365_3_gram49_run : box26365_3_gram43_right.bind (run row26365Orientation.signs 5 0x84308420804384628042) = box26365_3_gram49_run0 :=
  box26365_3_gram49_run0_eq

def box26365_3_gram49 : Tree 12 := .close 5 0x84308420804384628042
private theorem box26365_3_gram49_checked : box26365_3_gram49.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram43_right = true :=
  Tree.checkToFrom_close_eq box26365_3_gram49_run (by decide +kernel)

def box26365_3_gram43 : Tree 12 := .split 0 0x0 2 4 (-66044824685999) box26365_3_gram44 box26365_3_gram49
private theorem box26365_3_gram43_checked : box26365_3_gram43.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram33_right = true :=
  Tree.checkToFrom_split_eq box26365_3_gram43_run box26365_3_gram43_left_eq box26365_3_gram43_right_eq box26365_3_gram44_checked box26365_3_gram49_checked

def box26365_3_gram33 : Tree 12 := .split 0 0x0 2 9 (-158156286363845) box26365_3_gram34 box26365_3_gram43
theorem box26365_3_gram33_checked : box26365_3_gram33.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box26365_3_gram33_run box26365_3_gram33_left_eq box26365_3_gram33_right_eq box26365_3_gram34_checked box26365_3_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
