module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27639Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27639 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27639_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27639Pattern row27639Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box27639_15_start : Option (Grid 12) := box27639_15_startRows.map Grid.ofRows
private theorem box27639_15_start_eq : (some (angleStart row27639Pattern row27639Cuts (209329421742506, 209698857649439))) = box27639_15_start := by decide +kernel

private def box27639_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_15_start.bind (run row27639Orientation.signs 2 0x86b19140))).map Grid.toRows)
private def box27639_15_gram0_run0 : Option (Grid 12) := box27639_15_gram0_run0Rows.map Grid.ofRows
private theorem box27639_15_gram0_run0_eq : (box27639_15_start.bind (run row27639Orientation.signs 2 0x86b19140)) = box27639_15_gram0_run0 := by decide +kernel

private theorem box27639_15_gram0_run : box27639_15_start.bind (run row27639Orientation.signs 2 0x86b19140) = box27639_15_gram0_run0 :=
  box27639_15_gram0_run0_eq

private def box27639_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_15_gram0_run0 0 0 1 9 (126491482290291) false).map Grid.toRows)
private def box27639_15_gram0_left : Option (Grid 12) := box27639_15_gram0_leftRows.map Grid.ofRows
private theorem box27639_15_gram0_left_eq : splitChild? row27639Orientation.signs box27639_15_gram0_run0 0 0 1 9 (126491482290291) false = box27639_15_gram0_left := by decide +kernel

private def box27639_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_15_gram0_run0 0 0 1 9 (126491482290291) true).map Grid.toRows)
private def box27639_15_gram0_right : Option (Grid 12) := box27639_15_gram0_rightRows.map Grid.ofRows
private theorem box27639_15_gram0_right_eq : splitChild? row27639Orientation.signs box27639_15_gram0_run0 0 0 1 9 (126491482290291) true = box27639_15_gram0_right := by decide +kernel

private def box27639_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_15_gram0_left.bind (run row27639Orientation.signs 2 0x96819861))).map Grid.toRows)
private def box27639_15_gram1_run0 : Option (Grid 12) := box27639_15_gram1_run0Rows.map Grid.ofRows
private theorem box27639_15_gram1_run0_eq : (box27639_15_gram0_left.bind (run row27639Orientation.signs 2 0x96819861)) = box27639_15_gram1_run0 := by decide +kernel

private theorem box27639_15_gram1_run : box27639_15_gram0_left.bind (run row27639Orientation.signs 2 0x96819861) = box27639_15_gram1_run0 :=
  box27639_15_gram1_run0_eq

private def box27639_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_15_gram1_run0 0 0 1 9 (89331267825665) false).map Grid.toRows)
private def box27639_15_gram1_left : Option (Grid 12) := box27639_15_gram1_leftRows.map Grid.ofRows
private theorem box27639_15_gram1_left_eq : splitChild? row27639Orientation.signs box27639_15_gram1_run0 0 0 1 9 (89331267825665) false = box27639_15_gram1_left := by decide +kernel

private def box27639_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_15_gram1_run0 0 0 1 9 (89331267825665) true).map Grid.toRows)
private def box27639_15_gram1_right : Option (Grid 12) := box27639_15_gram1_rightRows.map Grid.ofRows
private theorem box27639_15_gram1_right_eq : splitChild? row27639Orientation.signs box27639_15_gram1_run0 0 0 1 9 (89331267825665) true = box27639_15_gram1_right := by decide +kernel

private def box27639_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_15_gram1_left.bind (run row27639Orientation.signs 10 0x619891b68196b186618484938691439196819861))).map Grid.toRows)
private def box27639_15_gram2_run0 : Option (Grid 12) := box27639_15_gram2_run0Rows.map Grid.ofRows
private theorem box27639_15_gram2_run0_eq : (box27639_15_gram1_left.bind (run row27639Orientation.signs 10 0x619891b68196b186618484938691439196819861)) = box27639_15_gram2_run0 := by decide +kernel

private theorem box27639_15_gram2_run : box27639_15_gram1_left.bind (run row27639Orientation.signs 10 0x619891b68196b186618484938691439196819861) = box27639_15_gram2_run0 :=
  box27639_15_gram2_run0_eq

def box27639_15_gram2 : Tree 12 := .close 10 0x619891b68196b186618484938691439196819861
private theorem box27639_15_gram2_checked : box27639_15_gram2.checkToFrom row27639Orientation.signs (fun _ => false) box27639_15_gram1_left = true :=
  Tree.checkToFrom_close_eq box27639_15_gram2_run (by decide +kernel)

private def box27639_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_15_gram1_right.bind (run row27639Orientation.signs 13 0x6194819396819861619481939681986161948193968198616194))).map Grid.toRows)
private def box27639_15_gram3_run0 : Option (Grid 12) := box27639_15_gram3_run0Rows.map Grid.ofRows
private theorem box27639_15_gram3_run0_eq : (box27639_15_gram1_right.bind (run row27639Orientation.signs 13 0x6194819396819861619481939681986161948193968198616194)) = box27639_15_gram3_run0 := by decide +kernel

private theorem box27639_15_gram3_run : box27639_15_gram1_right.bind (run row27639Orientation.signs 13 0x6194819396819861619481939681986161948193968198616194) = box27639_15_gram3_run0 :=
  box27639_15_gram3_run0_eq

private def box27639_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_15_gram3_run0 0 0 1 11 (55521874553695) false).map Grid.toRows)
private def box27639_15_gram3_left : Option (Grid 12) := box27639_15_gram3_leftRows.map Grid.ofRows
private theorem box27639_15_gram3_left_eq : splitChild? row27639Orientation.signs box27639_15_gram3_run0 0 0 1 11 (55521874553695) false = box27639_15_gram3_left := by decide +kernel

private def box27639_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_15_gram3_run0 0 0 1 11 (55521874553695) true).map Grid.toRows)
private def box27639_15_gram3_right : Option (Grid 12) := box27639_15_gram3_rightRows.map Grid.ofRows
private theorem box27639_15_gram3_right_eq : splitChild? row27639Orientation.signs box27639_15_gram3_run0 0 0 1 11 (55521874553695) true = box27639_15_gram3_right := by decide +kernel

private def box27639_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_15_gram3_left.bind (run row27639Orientation.signs 2 0x918698b1))).map Grid.toRows)
private def box27639_15_gram4_run0 : Option (Grid 12) := box27639_15_gram4_run0Rows.map Grid.ofRows
private theorem box27639_15_gram4_run0_eq : (box27639_15_gram3_left.bind (run row27639Orientation.signs 2 0x918698b1)) = box27639_15_gram4_run0 := by decide +kernel

private theorem box27639_15_gram4_run : box27639_15_gram3_left.bind (run row27639Orientation.signs 2 0x918698b1) = box27639_15_gram4_run0 :=
  box27639_15_gram4_run0_eq

def box27639_15_gram4 : Tree 12 := .close 2 0x918698b1
private theorem box27639_15_gram4_checked : box27639_15_gram4.checkToFrom row27639Orientation.signs (fun _ => false) box27639_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box27639_15_gram4_run (by decide +kernel)

private def box27639_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_15_gram3_right.bind (run row27639Orientation.signs 30 0x9461964161b991b861988196b18686919681986161988196918686919681986196b8619898b6819691868193986196b8619898b681b686b196819861))).map Grid.toRows)
private def box27639_15_gram5_run0 : Option (Grid 12) := box27639_15_gram5_run0Rows.map Grid.ofRows
private theorem box27639_15_gram5_run0_eq : (box27639_15_gram3_right.bind (run row27639Orientation.signs 30 0x9461964161b991b861988196b18686919681986161988196918686919681986196b8619898b6819691868193986196b8619898b681b686b196819861)) = box27639_15_gram5_run0 := by decide +kernel

private theorem box27639_15_gram5_run : box27639_15_gram3_right.bind (run row27639Orientation.signs 30 0x9461964161b991b861988196b18686919681986161988196918686919681986196b8619898b6819691868193986196b8619898b681b686b196819861) = box27639_15_gram5_run0 :=
  box27639_15_gram5_run0_eq

def box27639_15_gram5 : Tree 12 := .close 30 0x9461964161b991b861988196b18686919681986161988196918686919681986196b8619898b6819691868193986196b8619898b681b686b196819861
private theorem box27639_15_gram5_checked : box27639_15_gram5.checkToFrom row27639Orientation.signs (fun _ => false) box27639_15_gram3_right = true :=
  Tree.checkToFrom_close_eq box27639_15_gram5_run (by decide +kernel)

def box27639_15_gram3 : Tree 12 := .split 13 0x6194819396819861619481939681986161948193968198616194 1 11 (55521874553695) box27639_15_gram4 box27639_15_gram5
private theorem box27639_15_gram3_checked : box27639_15_gram3.checkToFrom row27639Orientation.signs (fun _ => false) box27639_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box27639_15_gram3_run box27639_15_gram3_left_eq box27639_15_gram3_right_eq box27639_15_gram4_checked box27639_15_gram5_checked

def box27639_15_gram1 : Tree 12 := .split 2 0x96819861 1 9 (89331267825665) box27639_15_gram2 box27639_15_gram3
private theorem box27639_15_gram1_checked : box27639_15_gram1.checkToFrom row27639Orientation.signs (fun _ => false) box27639_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27639_15_gram1_run box27639_15_gram1_left_eq box27639_15_gram1_right_eq box27639_15_gram2_checked box27639_15_gram3_checked

private def box27639_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_15_gram0_right.bind (run row27639Orientation.signs 1 0xa195))).map Grid.toRows)
private def box27639_15_gram6_run0 : Option (Grid 12) := box27639_15_gram6_run0Rows.map Grid.ofRows
private theorem box27639_15_gram6_run0_eq : (box27639_15_gram0_right.bind (run row27639Orientation.signs 1 0xa195)) = box27639_15_gram6_run0 := by decide +kernel

private theorem box27639_15_gram6_run : box27639_15_gram0_right.bind (run row27639Orientation.signs 1 0xa195) = box27639_15_gram6_run0 :=
  box27639_15_gram6_run0_eq

private def box27639_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_15_gram6_run0 0 0 1 9 (163651696754916) false).map Grid.toRows)
private def box27639_15_gram6_left : Option (Grid 12) := box27639_15_gram6_leftRows.map Grid.ofRows
private theorem box27639_15_gram6_left_eq : splitChild? row27639Orientation.signs box27639_15_gram6_run0 0 0 1 9 (163651696754916) false = box27639_15_gram6_left := by decide +kernel

private def box27639_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_15_gram6_run0 0 0 1 9 (163651696754916) true).map Grid.toRows)
private def box27639_15_gram6_right : Option (Grid 12) := box27639_15_gram6_rightRows.map Grid.ofRows
private theorem box27639_15_gram6_right_eq : splitChild? row27639Orientation.signs box27639_15_gram6_run0 0 0 1 9 (163651696754916) true = box27639_15_gram6_right := by decide +kernel

private def box27639_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_15_gram6_left.bind (run row27639Orientation.signs 10 0x6194819396816081986160948193968198619031))).map Grid.toRows)
private def box27639_15_gram7_run0 : Option (Grid 12) := box27639_15_gram7_run0Rows.map Grid.ofRows
private theorem box27639_15_gram7_run0_eq : (box27639_15_gram6_left.bind (run row27639Orientation.signs 10 0x6194819396816081986160948193968198619031)) = box27639_15_gram7_run0 := by decide +kernel

private theorem box27639_15_gram7_run : box27639_15_gram6_left.bind (run row27639Orientation.signs 10 0x6194819396816081986160948193968198619031) = box27639_15_gram7_run0 :=
  box27639_15_gram7_run0_eq

private def box27639_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_15_gram7_run0 0 0 1 11 (55029376997251) false).map Grid.toRows)
private def box27639_15_gram7_left : Option (Grid 12) := box27639_15_gram7_leftRows.map Grid.ofRows
private theorem box27639_15_gram7_left_eq : splitChild? row27639Orientation.signs box27639_15_gram7_run0 0 0 1 11 (55029376997251) false = box27639_15_gram7_left := by decide +kernel

private def box27639_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_15_gram7_run0 0 0 1 11 (55029376997251) true).map Grid.toRows)
private def box27639_15_gram7_right : Option (Grid 12) := box27639_15_gram7_rightRows.map Grid.ofRows
private theorem box27639_15_gram7_right_eq : splitChild? row27639Orientation.signs box27639_15_gram7_run0 0 0 1 11 (55029376997251) true = box27639_15_gram7_right := by decide +kernel

private theorem box27639_15_gram8_run : box27639_15_gram7_left.bind (run row27639Orientation.signs 0 0x0) = box27639_15_gram7_left :=
  run_from_zero row27639Orientation.signs 0 box27639_15_gram7_left

private def box27639_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_15_gram7_left 0 0 1 9 (145071589522603) false).map Grid.toRows)
private def box27639_15_gram8_left : Option (Grid 12) := box27639_15_gram8_leftRows.map Grid.ofRows
private theorem box27639_15_gram8_left_eq : splitChild? row27639Orientation.signs box27639_15_gram7_left 0 0 1 9 (145071589522603) false = box27639_15_gram8_left := by decide +kernel

private def box27639_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_15_gram7_left 0 0 1 9 (145071589522603) true).map Grid.toRows)
private def box27639_15_gram8_right : Option (Grid 12) := box27639_15_gram8_rightRows.map Grid.ofRows
private theorem box27639_15_gram8_right_eq : splitChild? row27639Orientation.signs box27639_15_gram7_left 0 0 1 9 (145071589522603) true = box27639_15_gram8_right := by decide +kernel

private def box27639_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_15_gram8_left.bind (run row27639Orientation.signs 32 0x91609130612090b6b096b0619631603163216021213032103261219092b663916381b2619231216092306120321060948193986140316021216061946094819343914091968198619031))).map Grid.toRows)
private def box27639_15_gram9_run0 : Option (Grid 12) := box27639_15_gram9_run0Rows.map Grid.ofRows
private theorem box27639_15_gram9_run0_eq : (box27639_15_gram8_left.bind (run row27639Orientation.signs 32 0x91609130612090b6b096b0619631603163216021213032103261219092b663916381b2619231216092306120321060948193986140316021216061946094819343914091968198619031)) = box27639_15_gram9_run0 := by decide +kernel

private def box27639_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_15_gram9_run0.bind (run row27639Orientation.signs 5 0x91609130612090b6b096))).map Grid.toRows)
private def box27639_15_gram9_run32 : Option (Grid 12) := box27639_15_gram9_run32Rows.map Grid.ofRows
private theorem box27639_15_gram9_run32_eq : (box27639_15_gram9_run0.bind (run row27639Orientation.signs 5 0x91609130612090b6b096)) = box27639_15_gram9_run32 := by decide +kernel

private theorem box27639_15_gram9_run : box27639_15_gram8_left.bind (run row27639Orientation.signs 37 0x91609130612090b6b096b0619631603163216021213032103261219092b663916381b2619231216092306120321060948193986140316021216061946094819343914091968198619031) = box27639_15_gram9_run32 :=
  run_from_eq row27639Orientation.signs 32 5 0x91609130612090b6b096b0619631603163216021213032103261219092b663916381b2619231216092306120321060948193986140316021216061946094819343914091968198619031 box27639_15_gram9_run0_eq (box27639_15_gram9_run32_eq)

def box27639_15_gram9 : Tree 12 := .close 37 0x91609130612090b6b096b0619631603163216021213032103261219092b663916381b2619231216092306120321060948193986140316021216061946094819343914091968198619031
private theorem box27639_15_gram9_checked : box27639_15_gram9.checkToFrom row27639Orientation.signs (fun _ => false) box27639_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box27639_15_gram9_run (by decide +kernel)

private def box27639_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_15_gram8_right.bind (run row27639Orientation.signs 32 0x9132926132619631923163212130321032616321213032612190321092b63291b26192312190321092312160321092b6b2619631602121606120609496816381403163948193439198619031))).map Grid.toRows)
private def box27639_15_gram10_run0 : Option (Grid 12) := box27639_15_gram10_run0Rows.map Grid.ofRows
private theorem box27639_15_gram10_run0_eq : (box27639_15_gram8_right.bind (run row27639Orientation.signs 32 0x9132926132619631923163212130321032616321213032612190321092b63291b26192312190321092312160321092b6b2619631602121606120609496816381403163948193439198619031)) = box27639_15_gram10_run0 := by decide +kernel

private def box27639_15_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_15_gram10_run0.bind (run row27639Orientation.signs 6 0x913292613261963192316321))).map Grid.toRows)
private def box27639_15_gram10_run32 : Option (Grid 12) := box27639_15_gram10_run32Rows.map Grid.ofRows
private theorem box27639_15_gram10_run32_eq : (box27639_15_gram10_run0.bind (run row27639Orientation.signs 6 0x913292613261963192316321)) = box27639_15_gram10_run32 := by decide +kernel

private theorem box27639_15_gram10_run : box27639_15_gram8_right.bind (run row27639Orientation.signs 38 0x9132926132619631923163212130321032616321213032612190321092b63291b26192312190321092312160321092b6b2619631602121606120609496816381403163948193439198619031) = box27639_15_gram10_run32 :=
  run_from_eq row27639Orientation.signs 32 6 0x9132926132619631923163212130321032616321213032612190321092b63291b26192312190321092312160321092b6b2619631602121606120609496816381403163948193439198619031 box27639_15_gram10_run0_eq (box27639_15_gram10_run32_eq)

def box27639_15_gram10 : Tree 12 := .close 38 0x9132926132619631923163212130321032616321213032612190321092b63291b26192312190321092312160321092b6b2619631602121606120609496816381403163948193439198619031
private theorem box27639_15_gram10_checked : box27639_15_gram10.checkToFrom row27639Orientation.signs (fun _ => false) box27639_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box27639_15_gram10_run (by decide +kernel)

def box27639_15_gram8 : Tree 12 := .split 0 0x0 1 9 (145071589522603) box27639_15_gram9 box27639_15_gram10
private theorem box27639_15_gram8_checked : box27639_15_gram8.checkToFrom row27639Orientation.signs (fun _ => false) box27639_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box27639_15_gram8_run box27639_15_gram8_left_eq box27639_15_gram8_right_eq box27639_15_gram9_checked box27639_15_gram10_checked

private def box27639_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_15_gram7_right.bind (run row27639Orientation.signs 23 0x219098b692b6b261a051219092b650b1b2612190216096b898b692b696b898b6b286b186619496b186b1b261b061))).map Grid.toRows)
private def box27639_15_gram11_run0 : Option (Grid 12) := box27639_15_gram11_run0Rows.map Grid.ofRows
private theorem box27639_15_gram11_run0_eq : (box27639_15_gram7_right.bind (run row27639Orientation.signs 23 0x219098b692b6b261a051219092b650b1b2612190216096b898b692b696b898b6b286b186619496b186b1b261b061)) = box27639_15_gram11_run0 := by decide +kernel

private theorem box27639_15_gram11_run : box27639_15_gram7_right.bind (run row27639Orientation.signs 23 0x219098b692b6b261a051219092b650b1b2612190216096b898b692b696b898b6b286b186619496b186b1b261b061) = box27639_15_gram11_run0 :=
  box27639_15_gram11_run0_eq

private def box27639_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_15_gram11_run0 0 0 1 9 (145071589522603) false).map Grid.toRows)
private def box27639_15_gram11_left : Option (Grid 12) := box27639_15_gram11_leftRows.map Grid.ofRows
private theorem box27639_15_gram11_left_eq : splitChild? row27639Orientation.signs box27639_15_gram11_run0 0 0 1 9 (145071589522603) false = box27639_15_gram11_left := by decide +kernel

private def box27639_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_15_gram11_run0 0 0 1 9 (145071589522603) true).map Grid.toRows)
private def box27639_15_gram11_right : Option (Grid 12) := box27639_15_gram11_rightRows.map Grid.ofRows
private theorem box27639_15_gram11_right_eq : splitChild? row27639Orientation.signs box27639_15_gram11_run0 0 0 1 9 (145071589522603) true = box27639_15_gram11_right := by decide +kernel

private def box27639_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_15_gram11_left.bind (run row27639Orientation.signs 32 0xa15252b1b2615261a29021306120321052a9a28792b6609465b152b1b26182613261a841923140316321a2902190321092b6b18663946194849381934391a091b2619231903121903210))).map Grid.toRows)
private def box27639_15_gram12_run0 : Option (Grid 12) := box27639_15_gram12_run0Rows.map Grid.ofRows
private theorem box27639_15_gram12_run0_eq : (box27639_15_gram11_left.bind (run row27639Orientation.signs 32 0xa15252b1b2615261a29021306120321052a9a28792b6609465b152b1b26182613261a841923140316321a2902190321092b6b18663946194849381934391a091b2619231903121903210)) = box27639_15_gram12_run0 := by decide +kernel

private def box27639_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_15_gram12_run0.bind (run row27639Orientation.signs 5 0xa15252b1b2615261a290))).map Grid.toRows)
private def box27639_15_gram12_run32 : Option (Grid 12) := box27639_15_gram12_run32Rows.map Grid.ofRows
private theorem box27639_15_gram12_run32_eq : (box27639_15_gram12_run0.bind (run row27639Orientation.signs 5 0xa15252b1b2615261a290)) = box27639_15_gram12_run32 := by decide +kernel

private theorem box27639_15_gram12_run : box27639_15_gram11_left.bind (run row27639Orientation.signs 37 0xa15252b1b2615261a29021306120321052a9a28792b6609465b152b1b26182613261a841923140316321a2902190321092b6b18663946194849381934391a091b2619231903121903210) = box27639_15_gram12_run32 :=
  run_from_eq row27639Orientation.signs 32 5 0xa15252b1b2615261a29021306120321052a9a28792b6609465b152b1b26182613261a841923140316321a2902190321092b6b18663946194849381934391a091b2619231903121903210 box27639_15_gram12_run0_eq (box27639_15_gram12_run32_eq)

def box27639_15_gram12 : Tree 12 := .close 37 0xa15252b1b2615261a29021306120321052a9a28792b6609465b152b1b26182613261a841923140316321a2902190321092b6b18663946194849381934391a091b2619231903121903210
private theorem box27639_15_gram12_checked : box27639_15_gram12.checkToFrom row27639Orientation.signs (fun _ => false) box27639_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box27639_15_gram12_run (by decide +kernel)

private def box27639_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_15_gram11_right.bind (run row27639Orientation.signs 1 0xb091))).map Grid.toRows)
private def box27639_15_gram13_run0 : Option (Grid 12) := box27639_15_gram13_run0Rows.map Grid.ofRows
private theorem box27639_15_gram13_run0_eq : (box27639_15_gram11_right.bind (run row27639Orientation.signs 1 0xb091)) = box27639_15_gram13_run0 := by decide +kernel

private theorem box27639_15_gram13_run : box27639_15_gram11_right.bind (run row27639Orientation.signs 1 0xb091) = box27639_15_gram13_run0 :=
  box27639_15_gram13_run0_eq

def box27639_15_gram13 : Tree 12 := .close 1 0xb091
private theorem box27639_15_gram13_checked : box27639_15_gram13.checkToFrom row27639Orientation.signs (fun _ => false) box27639_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box27639_15_gram13_run (by decide +kernel)

def box27639_15_gram11 : Tree 12 := .split 23 0x219098b692b6b261a051219092b650b1b2612190216096b898b692b696b898b6b286b186619496b186b1b261b061 1 9 (145071589522603) box27639_15_gram12 box27639_15_gram13
private theorem box27639_15_gram11_checked : box27639_15_gram11.checkToFrom row27639Orientation.signs (fun _ => false) box27639_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box27639_15_gram11_run box27639_15_gram11_left_eq box27639_15_gram11_right_eq box27639_15_gram12_checked box27639_15_gram13_checked

def box27639_15_gram7 : Tree 12 := .split 10 0x6194819396816081986160948193968198619031 1 11 (55029376997251) box27639_15_gram8 box27639_15_gram11
private theorem box27639_15_gram7_checked : box27639_15_gram7.checkToFrom row27639Orientation.signs (fun _ => false) box27639_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box27639_15_gram7_run box27639_15_gram7_left_eq box27639_15_gram7_right_eq box27639_15_gram8_checked box27639_15_gram11_checked

private def box27639_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_15_gram6_right.bind (run row27639Orientation.signs 32 0xb1956194609498b196b195b190314031b19561948193915398b196b195b14351a0515310b19595b15491439150919031b1956194915396b195315310a1955091))).map Grid.toRows)
private def box27639_15_gram14_run0 : Option (Grid 12) := box27639_15_gram14_run0Rows.map Grid.ofRows
private theorem box27639_15_gram14_run0_eq : (box27639_15_gram6_right.bind (run row27639Orientation.signs 32 0xb1956194609498b196b195b190314031b19561948193915398b196b195b14351a0515310b19595b15491439150919031b1956194915396b195315310a1955091)) = box27639_15_gram14_run0 := by decide +kernel

private theorem box27639_15_gram14_run : box27639_15_gram6_right.bind (run row27639Orientation.signs 32 0xb1956194609498b196b195b190314031b19561948193915398b196b195b14351a0515310b19595b15491439150919031b1956194915396b195315310a1955091) = box27639_15_gram14_run0 :=
  box27639_15_gram14_run0_eq

private def box27639_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_15_gram14_run0 0 0 1 9 (178259256264458) false).map Grid.toRows)
private def box27639_15_gram14_left : Option (Grid 12) := box27639_15_gram14_leftRows.map Grid.ofRows
private theorem box27639_15_gram14_left_eq : splitChild? row27639Orientation.signs box27639_15_gram14_run0 0 0 1 9 (178259256264458) false = box27639_15_gram14_left := by decide +kernel

private def box27639_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27639Orientation.signs box27639_15_gram14_run0 0 0 1 9 (178259256264458) true).map Grid.toRows)
private def box27639_15_gram14_right : Option (Grid 12) := box27639_15_gram14_rightRows.map Grid.ofRows
private theorem box27639_15_gram14_right_eq : splitChild? row27639Orientation.signs box27639_15_gram14_run0 0 0 1 9 (178259256264458) true = box27639_15_gram14_right := by decide +kernel

private def box27639_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_15_gram14_left.bind (run row27639Orientation.signs 32 0x312032a9a28792b6b2618261a841a34192318490a290a94021306120b210321092b6b195326563946094849395b165b1b261435140315290219021809250823065205310b2105210321052a992b6b195a095619460948193809395b154914391b09180915091b26190312160a940))).map Grid.toRows)
private def box27639_15_gram15_run0 : Option (Grid 12) := box27639_15_gram15_run0Rows.map Grid.ofRows
private theorem box27639_15_gram15_run0_eq : (box27639_15_gram14_left.bind (run row27639Orientation.signs 32 0x312032a9a28792b6b2618261a841a34192318490a290a94021306120b210321092b6b195326563946094849395b165b1b261435140315290219021809250823065205310b2105210321052a992b6b195a095619460948193809395b154914391b09180915091b26190312160a940)) = box27639_15_gram15_run0 := by decide +kernel

private def box27639_15_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_15_gram15_run0.bind (run row27639Orientation.signs 23 0x312032a9a28792b6b2618261a841a34192318490a290a94021306120b210321092b6b195326563946094849395b1))).map Grid.toRows)
private def box27639_15_gram15_run32 : Option (Grid 12) := box27639_15_gram15_run32Rows.map Grid.ofRows
private theorem box27639_15_gram15_run32_eq : (box27639_15_gram15_run0.bind (run row27639Orientation.signs 23 0x312032a9a28792b6b2618261a841a34192318490a290a94021306120b210321092b6b195326563946094849395b1)) = box27639_15_gram15_run32 := by decide +kernel

private theorem box27639_15_gram15_run : box27639_15_gram14_left.bind (run row27639Orientation.signs 55 0x312032a9a28792b6b2618261a841a34192318490a290a94021306120b210321092b6b195326563946094849395b165b1b261435140315290219021809250823065205310b2105210321052a992b6b195a095619460948193809395b154914391b09180915091b26190312160a940) = box27639_15_gram15_run32 :=
  run_from_eq row27639Orientation.signs 32 23 0x312032a9a28792b6b2618261a841a34192318490a290a94021306120b210321092b6b195326563946094849395b165b1b261435140315290219021809250823065205310b2105210321052a992b6b195a095619460948193809395b154914391b09180915091b26190312160a940 box27639_15_gram15_run0_eq (box27639_15_gram15_run32_eq)

def box27639_15_gram15 : Tree 12 := .close 55 0x312032a9a28792b6b2618261a841a34192318490a290a94021306120b210321092b6b195326563946094849395b165b1b261435140315290219021809250823065205310b2105210321052a992b6b195a095619460948193809395b154914391b09180915091b26190312160a940
private theorem box27639_15_gram15_checked : box27639_15_gram15.checkToFrom row27639Orientation.signs (fun _ => false) box27639_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box27639_15_gram15_run (by decide +kernel)

private def box27639_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27639_15_gram14_right.bind (run row27639Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27639_15_gram16_run0 : Option (Grid 12) := box27639_15_gram16_run0Rows.map Grid.ofRows
private theorem box27639_15_gram16_run0_eq : (box27639_15_gram14_right.bind (run row27639Orientation.signs 1 0x9051)) = box27639_15_gram16_run0 := by decide +kernel

private theorem box27639_15_gram16_run : box27639_15_gram14_right.bind (run row27639Orientation.signs 1 0x9051) = box27639_15_gram16_run0 :=
  box27639_15_gram16_run0_eq

def box27639_15_gram16 : Tree 12 := .close 1 0x9051
private theorem box27639_15_gram16_checked : box27639_15_gram16.checkToFrom row27639Orientation.signs (fun _ => false) box27639_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box27639_15_gram16_run (by decide +kernel)

def box27639_15_gram14 : Tree 12 := .split 32 0xb1956194609498b196b195b190314031b19561948193915398b196b195b14351a0515310b19595b15491439150919031b1956194915396b195315310a1955091 1 9 (178259256264458) box27639_15_gram15 box27639_15_gram16
private theorem box27639_15_gram14_checked : box27639_15_gram14.checkToFrom row27639Orientation.signs (fun _ => false) box27639_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box27639_15_gram14_run box27639_15_gram14_left_eq box27639_15_gram14_right_eq box27639_15_gram15_checked box27639_15_gram16_checked

def box27639_15_gram6 : Tree 12 := .split 1 0xa195 1 9 (163651696754916) box27639_15_gram7 box27639_15_gram14
private theorem box27639_15_gram6_checked : box27639_15_gram6.checkToFrom row27639Orientation.signs (fun _ => false) box27639_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27639_15_gram6_run box27639_15_gram6_left_eq box27639_15_gram6_right_eq box27639_15_gram7_checked box27639_15_gram14_checked

def box27639_15_gram0 : Tree 12 := .split 2 0x86b19140 1 9 (126491482290291) box27639_15_gram1 box27639_15_gram6
private theorem box27639_15_gram0_checked : box27639_15_gram0.checkToFrom row27639Orientation.signs (fun _ => false) box27639_15_start = true :=
  Tree.checkToFrom_split_eq box27639_15_gram0_run box27639_15_gram0_left_eq box27639_15_gram0_right_eq box27639_15_gram1_checked box27639_15_gram6_checked

def box27639_15 : CoherenceTree 12 := .box box27639_15_gram0

theorem box27639_15_checked : box27639_15.withAngles row27639Pattern row27639Orientation.signs row27639Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27639Pattern) (s := row27639Orientation.signs) (cuts := row27639Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27639_15_gram0)
    box27639_15_start_eq box27639_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
