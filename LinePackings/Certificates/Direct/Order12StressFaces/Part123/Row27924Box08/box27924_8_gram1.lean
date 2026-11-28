module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box08.Bounds

/-! # Gram checks for row 27924 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27924_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram0_left.bind (run row27924Orientation.signs 9 0x321050212130321021303210213082713271))).map Grid.toRows)
private def box27924_8_gram1_run0 : Option (Grid 12) := box27924_8_gram1_run0Rows.map Grid.ofRows
private theorem box27924_8_gram1_run0_eq : (box27924_8_gram0_left.bind (run row27924Orientation.signs 9 0x321050212130321021303210213082713271)) = box27924_8_gram1_run0 := by decide +kernel

private theorem box27924_8_gram1_run : box27924_8_gram0_left.bind (run row27924Orientation.signs 9 0x321050212130321021303210213082713271) = box27924_8_gram1_run0 :=
  box27924_8_gram1_run0_eq

private def box27924_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram1_run0 0 0 3 7 (82089221643263) false).map Grid.toRows)
private def box27924_8_gram1_left : Option (Grid 12) := box27924_8_gram1_leftRows.map Grid.ofRows
private theorem box27924_8_gram1_left_eq : splitChild? row27924Orientation.signs box27924_8_gram1_run0 0 0 3 7 (82089221643263) false = box27924_8_gram1_left := by decide +kernel

private def box27924_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram1_run0 0 0 3 7 (82089221643263) true).map Grid.toRows)
private def box27924_8_gram1_right : Option (Grid 12) := box27924_8_gram1_rightRows.map Grid.ofRows
private theorem box27924_8_gram1_right_eq : splitChild? row27924Orientation.signs box27924_8_gram1_run0 0 0 3 7 (82089221643263) true = box27924_8_gram1_right := by decide +kernel

private theorem box27924_8_gram2_run : box27924_8_gram1_left.bind (run row27924Orientation.signs 0 0x0) = box27924_8_gram1_left :=
  run_from_zero row27924Orientation.signs 0 box27924_8_gram1_left

private def box27924_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram1_left 0 0 1 7 (-152561725720473) false).map Grid.toRows)
private def box27924_8_gram2_left : Option (Grid 12) := box27924_8_gram2_leftRows.map Grid.ofRows
private theorem box27924_8_gram2_left_eq : splitChild? row27924Orientation.signs box27924_8_gram1_left 0 0 1 7 (-152561725720473) false = box27924_8_gram2_left := by decide +kernel

private def box27924_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram1_left 0 0 1 7 (-152561725720473) true).map Grid.toRows)
private def box27924_8_gram2_right : Option (Grid 12) := box27924_8_gram2_rightRows.map Grid.ofRows
private theorem box27924_8_gram2_right_eq : splitChild? row27924Orientation.signs box27924_8_gram1_left 0 0 1 7 (-152561725720473) true = box27924_8_gram2_right := by decide +kernel

private def box27924_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram2_left.bind (run row27924Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27924_8_gram3_run0 : Option (Grid 12) := box27924_8_gram3_run0Rows.map Grid.ofRows
private theorem box27924_8_gram3_run0_eq : (box27924_8_gram2_left.bind (run row27924Orientation.signs 3 0x321021733271)) = box27924_8_gram3_run0 := by decide +kernel

private theorem box27924_8_gram3_run : box27924_8_gram2_left.bind (run row27924Orientation.signs 3 0x321021733271) = box27924_8_gram3_run0 :=
  box27924_8_gram3_run0_eq

def box27924_8_gram3 : Tree 12 := .close 3 0x321021733271
private theorem box27924_8_gram3_checked : box27924_8_gram3.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box27924_8_gram3_run (by decide +kernel)

private def box27924_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram2_right.bind (run row27924Orientation.signs 2 0x85415471))).map Grid.toRows)
private def box27924_8_gram4_run0 : Option (Grid 12) := box27924_8_gram4_run0Rows.map Grid.ofRows
private theorem box27924_8_gram4_run0_eq : (box27924_8_gram2_right.bind (run row27924Orientation.signs 2 0x85415471)) = box27924_8_gram4_run0 := by decide +kernel

private theorem box27924_8_gram4_run : box27924_8_gram2_right.bind (run row27924Orientation.signs 2 0x85415471) = box27924_8_gram4_run0 :=
  box27924_8_gram4_run0_eq

private def box27924_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram4_run0 0 0 3 7 (52160128020677) false).map Grid.toRows)
private def box27924_8_gram4_left : Option (Grid 12) := box27924_8_gram4_leftRows.map Grid.ofRows
private theorem box27924_8_gram4_left_eq : splitChild? row27924Orientation.signs box27924_8_gram4_run0 0 0 3 7 (52160128020677) false = box27924_8_gram4_left := by decide +kernel

private def box27924_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram4_run0 0 0 3 7 (52160128020677) true).map Grid.toRows)
private def box27924_8_gram4_right : Option (Grid 12) := box27924_8_gram4_rightRows.map Grid.ofRows
private theorem box27924_8_gram4_right_eq : splitChild? row27924Orientation.signs box27924_8_gram4_run0 0 0 3 7 (52160128020677) true = box27924_8_gram4_right := by decide +kernel

private def box27924_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram4_left.bind (run row27924Orientation.signs 2 0x9783b753))).map Grid.toRows)
private def box27924_8_gram5_run0 : Option (Grid 12) := box27924_8_gram5_run0Rows.map Grid.ofRows
private theorem box27924_8_gram5_run0_eq : (box27924_8_gram4_left.bind (run row27924Orientation.signs 2 0x9783b753)) = box27924_8_gram5_run0 := by decide +kernel

private theorem box27924_8_gram5_run : box27924_8_gram4_left.bind (run row27924Orientation.signs 2 0x9783b753) = box27924_8_gram5_run0 :=
  box27924_8_gram5_run0_eq

private def box27924_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram5_run0 0 0 1 7 (-133087064361135) false).map Grid.toRows)
private def box27924_8_gram5_left : Option (Grid 12) := box27924_8_gram5_leftRows.map Grid.ofRows
private theorem box27924_8_gram5_left_eq : splitChild? row27924Orientation.signs box27924_8_gram5_run0 0 0 1 7 (-133087064361135) false = box27924_8_gram5_left := by decide +kernel

private def box27924_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram5_run0 0 0 1 7 (-133087064361135) true).map Grid.toRows)
private def box27924_8_gram5_right : Option (Grid 12) := box27924_8_gram5_rightRows.map Grid.ofRows
private theorem box27924_8_gram5_right_eq : splitChild? row27924Orientation.signs box27924_8_gram5_run0 0 0 1 7 (-133087064361135) true = box27924_8_gram5_right := by decide +kernel

private def box27924_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram5_left.bind (run row27924Orientation.signs 32 0x6052a28150414231403153212130431032105273635221303210403153214350213032105273507342514051a5418541a041403153215021435021303210b175217354714371827132717031))).map Grid.toRows)
private def box27924_8_gram6_run0 : Option (Grid 12) := box27924_8_gram6_run0Rows.map Grid.ofRows
private theorem box27924_8_gram6_run0_eq : (box27924_8_gram5_left.bind (run row27924Orientation.signs 32 0x6052a28150414231403153212130431032105273635221303210403153214350213032105273507342514051a5418541a041403153215021435021303210b175217354714371827132717031)) = box27924_8_gram6_run0 := by decide +kernel

private def box27924_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram6_run0.bind (run row27924Orientation.signs 6 0x6052a2815041423140315321))).map Grid.toRows)
private def box27924_8_gram6_run32 : Option (Grid 12) := box27924_8_gram6_run32Rows.map Grid.ofRows
private theorem box27924_8_gram6_run32_eq : (box27924_8_gram6_run0.bind (run row27924Orientation.signs 6 0x6052a2815041423140315321)) = box27924_8_gram6_run32 := by decide +kernel

private theorem box27924_8_gram6_run : box27924_8_gram5_left.bind (run row27924Orientation.signs 38 0x6052a28150414231403153212130431032105273635221303210403153214350213032105273507342514051a5418541a041403153215021435021303210b175217354714371827132717031) = box27924_8_gram6_run32 :=
  run_from_eq row27924Orientation.signs 32 6 0x6052a28150414231403153212130431032105273635221303210403153214350213032105273507342514051a5418541a041403153215021435021303210b175217354714371827132717031 box27924_8_gram6_run0_eq (box27924_8_gram6_run32_eq)

private def box27924_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram6_run32 0 0 3 7 (37195581209384) false).map Grid.toRows)
private def box27924_8_gram6_left : Option (Grid 12) := box27924_8_gram6_leftRows.map Grid.ofRows
private theorem box27924_8_gram6_left_eq : splitChild? row27924Orientation.signs box27924_8_gram6_run32 0 0 3 7 (37195581209384) false = box27924_8_gram6_left := by decide +kernel

private def box27924_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram6_run32 0 0 3 7 (37195581209384) true).map Grid.toRows)
private def box27924_8_gram6_right : Option (Grid 12) := box27924_8_gram6_rightRows.map Grid.ofRows
private theorem box27924_8_gram6_right_eq : splitChild? row27924Orientation.signs box27924_8_gram6_run32 0 0 3 7 (37195581209384) true = box27924_8_gram6_right := by decide +kernel

private def box27924_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram6_left.bind (run row27924Orientation.signs 28 0xa26552a4a584a85465b3a56263525321b397a2b6a58465b36573b2735273b75363726352ba8185215321b39776b39783b8735273b7536320))).map Grid.toRows)
private def box27924_8_gram7_run0 : Option (Grid 12) := box27924_8_gram7_run0Rows.map Grid.ofRows
private theorem box27924_8_gram7_run0_eq : (box27924_8_gram6_left.bind (run row27924Orientation.signs 28 0xa26552a4a584a85465b3a56263525321b397a2b6a58465b36573b2735273b75363726352ba8185215321b39776b39783b8735273b7536320)) = box27924_8_gram7_run0 := by decide +kernel

private theorem box27924_8_gram7_run : box27924_8_gram6_left.bind (run row27924Orientation.signs 28 0xa26552a4a584a85465b3a56263525321b397a2b6a58465b36573b2735273b75363726352ba8185215321b39776b39783b8735273b7536320) = box27924_8_gram7_run0 :=
  box27924_8_gram7_run0_eq

def box27924_8_gram7 : Tree 12 := .close 28 0xa26552a4a584a85465b3a56263525321b397a2b6a58465b36573b2735273b75363726352ba8185215321b39776b39783b8735273b7536320
private theorem box27924_8_gram7_checked : box27924_8_gram7.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box27924_8_gram7_run (by decide +kernel)

private def box27924_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram6_right.bind (run row27924Orientation.signs 30 0x50a4a584a0545073a562a0626052a28154717031403185217321532150214350a584a08465b382735273217380735073653271324371327170316320))).map Grid.toRows)
private def box27924_8_gram8_run0 : Option (Grid 12) := box27924_8_gram8_run0Rows.map Grid.ofRows
private theorem box27924_8_gram8_run0_eq : (box27924_8_gram6_right.bind (run row27924Orientation.signs 30 0x50a4a584a0545073a562a0626052a28154717031403185217321532150214350a584a08465b382735273217380735073653271324371327170316320)) = box27924_8_gram8_run0 := by decide +kernel

private theorem box27924_8_gram8_run : box27924_8_gram6_right.bind (run row27924Orientation.signs 30 0x50a4a584a0545073a562a0626052a28154717031403185217321532150214350a584a08465b382735273217380735073653271324371327170316320) = box27924_8_gram8_run0 :=
  box27924_8_gram8_run0_eq

def box27924_8_gram8 : Tree 12 := .close 30 0x50a4a584a0545073a562a0626052a28154717031403185217321532150214350a584a08465b382735273217380735073653271324371327170316320
private theorem box27924_8_gram8_checked : box27924_8_gram8.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box27924_8_gram8_run (by decide +kernel)

def box27924_8_gram6 : Tree 12 := .split 38 0x6052a28150414231403153212130431032105273635221303210403153214350213032105273507342514051a5418541a041403153215021435021303210b175217354714371827132717031 3 7 (37195581209384) box27924_8_gram7 box27924_8_gram8
private theorem box27924_8_gram6_checked : box27924_8_gram6.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box27924_8_gram6_run box27924_8_gram6_left_eq box27924_8_gram6_right_eq box27924_8_gram7_checked box27924_8_gram8_checked

private def box27924_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram5_right.bind (run row27924Orientation.signs 8 0x5341a04140314371a541854143505471))).map Grid.toRows)
private def box27924_8_gram9_run0 : Option (Grid 12) := box27924_8_gram9_run0Rows.map Grid.ofRows
private theorem box27924_8_gram9_run0_eq : (box27924_8_gram5_right.bind (run row27924Orientation.signs 8 0x5341a04140314371a541854143505471)) = box27924_8_gram9_run0 := by decide +kernel

private theorem box27924_8_gram9_run : box27924_8_gram5_right.bind (run row27924Orientation.signs 8 0x5341a04140314371a541854143505471) = box27924_8_gram9_run0 :=
  box27924_8_gram9_run0_eq

private def box27924_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram9_run0 0 0 3 7 (37195581209384) false).map Grid.toRows)
private def box27924_8_gram9_left : Option (Grid 12) := box27924_8_gram9_leftRows.map Grid.ofRows
private theorem box27924_8_gram9_left_eq : splitChild? row27924Orientation.signs box27924_8_gram9_run0 0 0 3 7 (37195581209384) false = box27924_8_gram9_left := by decide +kernel

private def box27924_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram9_run0 0 0 3 7 (37195581209384) true).map Grid.toRows)
private def box27924_8_gram9_right : Option (Grid 12) := box27924_8_gram9_rightRows.map Grid.ofRows
private theorem box27924_8_gram9_right_eq : splitChild? row27924Orientation.signs box27924_8_gram9_run0 0 0 3 7 (37195581209384) true = box27924_8_gram9_right := by decide +kernel

private def box27924_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram9_left.bind (run row27924Orientation.signs 8 0xb397b873b753b397b753534197834371))).map Grid.toRows)
private def box27924_8_gram10_run0 : Option (Grid 12) := box27924_8_gram10_run0Rows.map Grid.ofRows
private theorem box27924_8_gram10_run0_eq : (box27924_8_gram9_left.bind (run row27924Orientation.signs 8 0xb397b873b753b397b753534197834371)) = box27924_8_gram10_run0 := by decide +kernel

private theorem box27924_8_gram10_run : box27924_8_gram9_left.bind (run row27924Orientation.signs 8 0xb397b873b753b397b753534197834371) = box27924_8_gram10_run0 :=
  box27924_8_gram10_run0_eq

private def box27924_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram10_run0 0 0 1 7 (-123349733681466) false).map Grid.toRows)
private def box27924_8_gram10_left : Option (Grid 12) := box27924_8_gram10_leftRows.map Grid.ofRows
private theorem box27924_8_gram10_left_eq : splitChild? row27924Orientation.signs box27924_8_gram10_run0 0 0 1 7 (-123349733681466) false = box27924_8_gram10_left := by decide +kernel

private def box27924_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram10_run0 0 0 1 7 (-123349733681466) true).map Grid.toRows)
private def box27924_8_gram10_right : Option (Grid 12) := box27924_8_gram10_rightRows.map Grid.ofRows
private theorem box27924_8_gram10_right_eq : splitChild? row27924Orientation.signs box27924_8_gram10_run0 0 0 1 7 (-123349733681466) true = box27924_8_gram10_right := by decide +kernel

private def box27924_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram10_left.bind (run row27924Orientation.signs 32 0x321021a832b7a2b6b2a6ba84b873b273b753ba43a352a2813210a5b9b397a2b69573b2735273b753b453ba43ba81b451534121303210b175a3842173547143713271))).map Grid.toRows)
private def box27924_8_gram11_run0 : Option (Grid 12) := box27924_8_gram11_run0Rows.map Grid.ofRows
private theorem box27924_8_gram11_run0_eq : (box27924_8_gram10_left.bind (run row27924Orientation.signs 32 0x321021a832b7a2b6b2a6ba84b873b273b753ba43a352a2813210a5b9b397a2b69573b2735273b753b453ba43ba81b451534121303210b175a3842173547143713271)) = box27924_8_gram11_run0 := by decide +kernel

private def box27924_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram11_run0.bind (run row27924Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27924_8_gram11_run32 : Option (Grid 12) := box27924_8_gram11_run32Rows.map Grid.ofRows
private theorem box27924_8_gram11_run32_eq : (box27924_8_gram11_run0.bind (run row27924Orientation.signs 1 0x3210)) = box27924_8_gram11_run32 := by decide +kernel

private theorem box27924_8_gram11_run : box27924_8_gram10_left.bind (run row27924Orientation.signs 33 0x321021a832b7a2b6b2a6ba84b873b273b753ba43a352a2813210a5b9b397a2b69573b2735273b753b453ba43ba81b451534121303210b175a3842173547143713271) = box27924_8_gram11_run32 :=
  run_from_eq row27924Orientation.signs 32 1 0x321021a832b7a2b6b2a6ba84b873b273b753ba43a352a2813210a5b9b397a2b69573b2735273b753b453ba43ba81b451534121303210b175a3842173547143713271 box27924_8_gram11_run0_eq (box27924_8_gram11_run32_eq)

def box27924_8_gram11 : Tree 12 := .close 33 0x321021a832b7a2b6b2a6ba84b873b273b753ba43a352a2813210a5b9b397a2b69573b2735273b753b453ba43ba81b451534121303210b175a3842173547143713271
private theorem box27924_8_gram11_checked : box27924_8_gram11.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box27924_8_gram11_run (by decide +kernel)

private def box27924_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram10_right.bind (run row27924Orientation.signs 18 0x521021a8a2b6ba84b873b273b753b453ba435341504140313270b475a384547143717031))).map Grid.toRows)
private def box27924_8_gram12_run0 : Option (Grid 12) := box27924_8_gram12_run0Rows.map Grid.ofRows
private theorem box27924_8_gram12_run0_eq : (box27924_8_gram10_right.bind (run row27924Orientation.signs 18 0x521021a8a2b6ba84b873b273b753b453ba435341504140313270b475a384547143717031)) = box27924_8_gram12_run0 := by decide +kernel

private theorem box27924_8_gram12_run : box27924_8_gram10_right.bind (run row27924Orientation.signs 18 0x521021a8a2b6ba84b873b273b753b453ba435341504140313270b475a384547143717031) = box27924_8_gram12_run0 :=
  box27924_8_gram12_run0_eq

def box27924_8_gram12 : Tree 12 := .close 18 0x521021a8a2b6ba84b873b273b753b453ba435341504140313270b475a384547143717031
private theorem box27924_8_gram12_checked : box27924_8_gram12.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box27924_8_gram12_run (by decide +kernel)

def box27924_8_gram10 : Tree 12 := .split 8 0xb397b873b753b397b753534197834371 1 7 (-123349733681466) box27924_8_gram11 box27924_8_gram12
private theorem box27924_8_gram10_checked : box27924_8_gram10.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box27924_8_gram10_run box27924_8_gram10_left_eq box27924_8_gram10_right_eq box27924_8_gram11_checked box27924_8_gram12_checked

private def box27924_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram9_right.bind (run row27924Orientation.signs 32 0x91a2a19221303210a265a58465b392735273a5626352a281a52121303210b397a2b665b3b2735273b75365b26352ba902130632032108597b397a0849573b27352739173b0738073b753b2536052403121303210b3979175978392839573527321735073b753437132717031))).map Grid.toRows)
private def box27924_8_gram13_run0 : Option (Grid 12) := box27924_8_gram13_run0Rows.map Grid.ofRows
private theorem box27924_8_gram13_run0_eq : (box27924_8_gram9_right.bind (run row27924Orientation.signs 32 0x91a2a19221303210a265a58465b392735273a5626352a281a52121303210b397a2b665b3b2735273b75365b26352ba902130632032108597b397a0849573b27352739173b0738073b753b2536052403121303210b3979175978392839573527321735073b753437132717031)) = box27924_8_gram13_run0 := by decide +kernel

private def box27924_8_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram13_run0.bind (run row27924Orientation.signs 22 0x91a2a19221303210a265a58465b392735273a5626352a281a52121303210b397a2b665b3b2735273b75365b2))).map Grid.toRows)
private def box27924_8_gram13_run32 : Option (Grid 12) := box27924_8_gram13_run32Rows.map Grid.ofRows
private theorem box27924_8_gram13_run32_eq : (box27924_8_gram13_run0.bind (run row27924Orientation.signs 22 0x91a2a19221303210a265a58465b392735273a5626352a281a52121303210b397a2b665b3b2735273b75365b2)) = box27924_8_gram13_run32 := by decide +kernel

private theorem box27924_8_gram13_run : box27924_8_gram9_right.bind (run row27924Orientation.signs 54 0x91a2a19221303210a265a58465b392735273a5626352a281a52121303210b397a2b665b3b2735273b75365b26352ba902130632032108597b397a0849573b27352739173b0738073b753b2536052403121303210b3979175978392839573527321735073b753437132717031) = box27924_8_gram13_run32 :=
  run_from_eq row27924Orientation.signs 32 22 0x91a2a19221303210a265a58465b392735273a5626352a281a52121303210b397a2b665b3b2735273b75365b26352ba902130632032108597b397a0849573b27352739173b0738073b753b2536052403121303210b3979175978392839573527321735073b753437132717031 box27924_8_gram13_run0_eq (box27924_8_gram13_run32_eq)

def box27924_8_gram13 : Tree 12 := .close 54 0x91a2a19221303210a265a58465b392735273a5626352a281a52121303210b397a2b665b3b2735273b75365b26352ba902130632032108597b397a0849573b27352739173b0738073b753b2536052403121303210b3979175978392839573527321735073b753437132717031
private theorem box27924_8_gram13_checked : box27924_8_gram13.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box27924_8_gram13_run (by decide +kernel)

def box27924_8_gram9 : Tree 12 := .split 8 0x5341a04140314371a541854143505471 3 7 (37195581209384) box27924_8_gram10 box27924_8_gram13
private theorem box27924_8_gram9_checked : box27924_8_gram9.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box27924_8_gram9_run box27924_8_gram9_left_eq box27924_8_gram9_right_eq box27924_8_gram10_checked box27924_8_gram13_checked

def box27924_8_gram5 : Tree 12 := .split 2 0x9783b753 1 7 (-133087064361135) box27924_8_gram6 box27924_8_gram9
private theorem box27924_8_gram5_checked : box27924_8_gram5.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box27924_8_gram5_run box27924_8_gram5_left_eq box27924_8_gram5_right_eq box27924_8_gram6_checked box27924_8_gram9_checked

private def box27924_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram4_right.bind (run row27924Orientation.signs 32 0xa562a281a521a2b6a18465b363528132a541ba215287a2b6b2a665b385738273b25365b263525321ba902130632032105287b2a6a0848573b273b0738073b7536052a2817031403185215321ba904350213032105287a0848273b07390735073b75371327032b051403185215321a02150214350213032108273a281502121303210b1759783217380735073b753437132717031))).map Grid.toRows)
private def box27924_8_gram14_run0 : Option (Grid 12) := box27924_8_gram14_run0Rows.map Grid.ofRows
private theorem box27924_8_gram14_run0_eq : (box27924_8_gram4_right.bind (run row27924Orientation.signs 32 0xa562a281a521a2b6a18465b363528132a541ba215287a2b6b2a665b385738273b25365b263525321ba902130632032105287b2a6a0848573b273b0738073b7536052a2817031403185215321ba904350213032105287a0848273b07390735073b75371327032b051403185215321a02150214350213032108273a281502121303210b1759783217380735073b753437132717031)) = box27924_8_gram14_run0 := by decide +kernel

private def box27924_8_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram14_run0.bind (run row27924Orientation.signs 32 0xa562a281a521a2b6a18465b363528132a541ba215287a2b6b2a665b385738273b25365b263525321ba902130632032105287b2a6a0848573b273b0738073b7536052a2817031403185215321ba90435021303210))).map Grid.toRows)
private def box27924_8_gram14_run32 : Option (Grid 12) := box27924_8_gram14_run32Rows.map Grid.ofRows
private theorem box27924_8_gram14_run32_eq : (box27924_8_gram14_run0.bind (run row27924Orientation.signs 32 0xa562a281a521a2b6a18465b363528132a541ba215287a2b6b2a665b385738273b25365b263525321ba902130632032105287b2a6a0848573b273b0738073b7536052a2817031403185215321ba90435021303210)) = box27924_8_gram14_run32 := by decide +kernel

private def box27924_8_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram14_run32.bind (run row27924Orientation.signs 10 0xa562a281a521a2b6a18465b363528132a541ba21))).map Grid.toRows)
private def box27924_8_gram14_run64 : Option (Grid 12) := box27924_8_gram14_run64Rows.map Grid.ofRows
private theorem box27924_8_gram14_run64_eq : (box27924_8_gram14_run32.bind (run row27924Orientation.signs 10 0xa562a281a521a2b6a18465b363528132a541ba21)) = box27924_8_gram14_run64 := by decide +kernel

private theorem box27924_8_gram14_run : box27924_8_gram4_right.bind (run row27924Orientation.signs 74 0xa562a281a521a2b6a18465b363528132a541ba215287a2b6b2a665b385738273b25365b263525321ba902130632032105287b2a6a0848573b273b0738073b7536052a2817031403185215321ba904350213032105287a0848273b07390735073b75371327032b051403185215321a02150214350213032108273a281502121303210b1759783217380735073b753437132717031) = box27924_8_gram14_run64 :=
  run_from_eq row27924Orientation.signs 32 42 0xa562a281a521a2b6a18465b363528132a541ba215287a2b6b2a665b385738273b25365b263525321ba902130632032105287b2a6a0848573b273b0738073b7536052a2817031403185215321ba904350213032105287a0848273b07390735073b75371327032b051403185215321a02150214350213032108273a281502121303210b1759783217380735073b753437132717031 box27924_8_gram14_run0_eq (run_from_eq row27924Orientation.signs 32 10 0xa562a281a521a2b6a18465b363528132a541ba215287a2b6b2a665b385738273b25365b263525321ba902130632032105287b2a6a0848573b273b0738073b7536052a2817031403185215321ba90435021303210 box27924_8_gram14_run32_eq (box27924_8_gram14_run64_eq))

def box27924_8_gram14 : Tree 12 := .close 74 0xa562a281a521a2b6a18465b363528132a541ba215287a2b6b2a665b385738273b25365b263525321ba902130632032105287b2a6a0848573b273b0738073b7536052a2817031403185215321ba904350213032105287a0848273b07390735073b75371327032b051403185215321a02150214350213032108273a281502121303210b1759783217380735073b753437132717031
private theorem box27924_8_gram14_checked : box27924_8_gram14.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box27924_8_gram14_run (by decide +kernel)

def box27924_8_gram4 : Tree 12 := .split 2 0x85415471 3 7 (52160128020677) box27924_8_gram5 box27924_8_gram14
private theorem box27924_8_gram4_checked : box27924_8_gram4.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box27924_8_gram4_run box27924_8_gram4_left_eq box27924_8_gram4_right_eq box27924_8_gram5_checked box27924_8_gram14_checked

def box27924_8_gram2 : Tree 12 := .split 0 0x0 1 7 (-152561725720473) box27924_8_gram3 box27924_8_gram4
private theorem box27924_8_gram2_checked : box27924_8_gram2.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box27924_8_gram2_run box27924_8_gram2_left_eq box27924_8_gram2_right_eq box27924_8_gram3_checked box27924_8_gram4_checked

private def box27924_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram1_right.bind (run row27924Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27924_8_gram15_run0 : Option (Grid 12) := box27924_8_gram15_run0Rows.map Grid.ofRows
private theorem box27924_8_gram15_run0_eq : (box27924_8_gram1_right.bind (run row27924Orientation.signs 1 0x3271)) = box27924_8_gram15_run0 := by decide +kernel

private theorem box27924_8_gram15_run : box27924_8_gram1_right.bind (run row27924Orientation.signs 1 0x3271) = box27924_8_gram15_run0 :=
  box27924_8_gram15_run0_eq

def box27924_8_gram15 : Tree 12 := .close 1 0x3271
private theorem box27924_8_gram15_checked : box27924_8_gram15.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box27924_8_gram15_run (by decide +kernel)

def box27924_8_gram1 : Tree 12 := .split 9 0x321050212130321021303210213082713271 3 7 (82089221643263) box27924_8_gram2 box27924_8_gram15
theorem box27924_8_gram1_checked : box27924_8_gram1.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27924_8_gram1_run box27924_8_gram1_left_eq box27924_8_gram1_right_eq box27924_8_gram2_checked box27924_8_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
