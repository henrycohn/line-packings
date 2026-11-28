module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box08.Bounds

/-! # Gram checks for row 26397 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26397_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram0_left.bind (run row26397Orientation.signs 1 0xa784))).map Grid.toRows)
private def box26397_8_gram1_run0 : Option (Grid 12) := box26397_8_gram1_run0Rows.map Grid.ofRows
private theorem box26397_8_gram1_run0_eq : (box26397_8_gram0_left.bind (run row26397Orientation.signs 1 0xa784)) = box26397_8_gram1_run0 := by decide +kernel

private theorem box26397_8_gram1_run : box26397_8_gram0_left.bind (run row26397Orientation.signs 1 0xa784) = box26397_8_gram1_run0 :=
  box26397_8_gram1_run0_eq

private def box26397_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram1_run0 0 0 2 4 (-107183306821087) false).map Grid.toRows)
private def box26397_8_gram1_left : Option (Grid 12) := box26397_8_gram1_leftRows.map Grid.ofRows
private theorem box26397_8_gram1_left_eq : splitChild? row26397Orientation.signs box26397_8_gram1_run0 0 0 2 4 (-107183306821087) false = box26397_8_gram1_left := by decide +kernel

private def box26397_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram1_run0 0 0 2 4 (-107183306821087) true).map Grid.toRows)
private def box26397_8_gram1_right : Option (Grid 12) := box26397_8_gram1_rightRows.map Grid.ofRows
private theorem box26397_8_gram1_right_eq : splitChild? row26397Orientation.signs box26397_8_gram1_run0 0 0 2 4 (-107183306821087) true = box26397_8_gram1_right := by decide +kernel

private def box26397_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram1_left.bind (run row26397Orientation.signs 2 0x32402140))).map Grid.toRows)
private def box26397_8_gram2_run0 : Option (Grid 12) := box26397_8_gram2_run0Rows.map Grid.ofRows
private theorem box26397_8_gram2_run0_eq : (box26397_8_gram1_left.bind (run row26397Orientation.signs 2 0x32402140)) = box26397_8_gram2_run0 := by decide +kernel

private theorem box26397_8_gram2_run : box26397_8_gram1_left.bind (run row26397Orientation.signs 2 0x32402140) = box26397_8_gram2_run0 :=
  box26397_8_gram2_run0_eq

private def box26397_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram2_run0 0 0 4 7 (-160892363325204) false).map Grid.toRows)
private def box26397_8_gram2_left : Option (Grid 12) := box26397_8_gram2_leftRows.map Grid.ofRows
private theorem box26397_8_gram2_left_eq : splitChild? row26397Orientation.signs box26397_8_gram2_run0 0 0 4 7 (-160892363325204) false = box26397_8_gram2_left := by decide +kernel

private def box26397_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram2_run0 0 0 4 7 (-160892363325204) true).map Grid.toRows)
private def box26397_8_gram2_right : Option (Grid 12) := box26397_8_gram2_rightRows.map Grid.ofRows
private theorem box26397_8_gram2_right_eq : splitChild? row26397Orientation.signs box26397_8_gram2_run0 0 0 4 7 (-160892363325204) true = box26397_8_gram2_right := by decide +kernel

private def box26397_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram2_left.bind (run row26397Orientation.signs 3 0x704373a9a784))).map Grid.toRows)
private def box26397_8_gram3_run0 : Option (Grid 12) := box26397_8_gram3_run0Rows.map Grid.ofRows
private theorem box26397_8_gram3_run0_eq : (box26397_8_gram2_left.bind (run row26397Orientation.signs 3 0x704373a9a784)) = box26397_8_gram3_run0 := by decide +kernel

private theorem box26397_8_gram3_run : box26397_8_gram2_left.bind (run row26397Orientation.signs 3 0x704373a9a784) = box26397_8_gram3_run0 :=
  box26397_8_gram3_run0_eq

def box26397_8_gram3 : Tree 12 := .close 3 0x704373a9a784
private theorem box26397_8_gram3_checked : box26397_8_gram3.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box26397_8_gram3_run (by decide +kernel)

private theorem box26397_8_gram4_run : box26397_8_gram2_right.bind (run row26397Orientation.signs 0 0x0) = box26397_8_gram2_right :=
  run_from_zero row26397Orientation.signs 0 box26397_8_gram2_right

private def box26397_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram2_right 0 0 2 4 (-142714697077499) false).map Grid.toRows)
private def box26397_8_gram4_left : Option (Grid 12) := box26397_8_gram4_leftRows.map Grid.ofRows
private theorem box26397_8_gram4_left_eq : splitChild? row26397Orientation.signs box26397_8_gram2_right 0 0 2 4 (-142714697077499) false = box26397_8_gram4_left := by decide +kernel

private def box26397_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram2_right 0 0 2 4 (-142714697077499) true).map Grid.toRows)
private def box26397_8_gram4_right : Option (Grid 12) := box26397_8_gram4_rightRows.map Grid.ofRows
private theorem box26397_8_gram4_right_eq : splitChild? row26397Orientation.signs box26397_8_gram2_right 0 0 2 4 (-142714697077499) true = box26397_8_gram4_right := by decide +kernel

private def box26397_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram4_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_8_gram5_run0 : Option (Grid 12) := box26397_8_gram5_run0Rows.map Grid.ofRows
private theorem box26397_8_gram5_run0_eq : (box26397_8_gram4_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_8_gram5_run0 := by decide +kernel

private theorem box26397_8_gram5_run : box26397_8_gram4_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_8_gram5_run0 :=
  box26397_8_gram5_run0_eq

def box26397_8_gram5 : Tree 12 := .close 1 0x4120
private theorem box26397_8_gram5_checked : box26397_8_gram5.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box26397_8_gram5_run (by decide +kernel)

private def box26397_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram4_right.bind (run row26397Orientation.signs 9 0x529391326340639460949674927471647642))).map Grid.toRows)
private def box26397_8_gram6_run0 : Option (Grid 12) := box26397_8_gram6_run0Rows.map Grid.ofRows
private theorem box26397_8_gram6_run0_eq : (box26397_8_gram4_right.bind (run row26397Orientation.signs 9 0x529391326340639460949674927471647642)) = box26397_8_gram6_run0 := by decide +kernel

private theorem box26397_8_gram6_run : box26397_8_gram4_right.bind (run row26397Orientation.signs 9 0x529391326340639460949674927471647642) = box26397_8_gram6_run0 :=
  box26397_8_gram6_run0_eq

private def box26397_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram6_run0 0 0 4 7 (-137782141837352) false).map Grid.toRows)
private def box26397_8_gram6_left : Option (Grid 12) := box26397_8_gram6_leftRows.map Grid.ofRows
private theorem box26397_8_gram6_left_eq : splitChild? row26397Orientation.signs box26397_8_gram6_run0 0 0 4 7 (-137782141837352) false = box26397_8_gram6_left := by decide +kernel

private def box26397_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram6_run0 0 0 4 7 (-137782141837352) true).map Grid.toRows)
private def box26397_8_gram6_right : Option (Grid 12) := box26397_8_gram6_rightRows.map Grid.ofRows
private theorem box26397_8_gram6_right_eq : splitChild? row26397Orientation.signs box26397_8_gram6_run0 0 0 4 7 (-137782141837352) true = box26397_8_gram6_right := by decide +kernel

private def box26397_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram6_left.bind (run row26397Orientation.signs 32 0x612060b990b621b5b9a5b184b264b0645293b083ba7395739273804360927532b041b4a873a8a497b387ba85b47584758574b964736475a3a7935293904275325432b4719640634073a9b4876394329471946094a7847584967492747364716476428471))).map Grid.toRows)
private def box26397_8_gram7_run0 : Option (Grid 12) := box26397_8_gram7_run0Rows.map Grid.ofRows
private theorem box26397_8_gram7_run0_eq : (box26397_8_gram6_left.bind (run row26397Orientation.signs 32 0x612060b990b621b5b9a5b184b264b0645293b083ba7395739273804360927532b041b4a873a8a497b387ba85b47584758574b964736475a3a7935293904275325432b4719640634073a9b4876394329471946094a7847584967492747364716476428471)) = box26397_8_gram7_run0 := by decide +kernel

private def box26397_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram7_run0.bind (run row26397Orientation.signs 18 0x612060b990b621b5b9a5b184b264b0645293b083ba7395739273804360927532b041b4a8))).map Grid.toRows)
private def box26397_8_gram7_run32 : Option (Grid 12) := box26397_8_gram7_run32Rows.map Grid.ofRows
private theorem box26397_8_gram7_run32_eq : (box26397_8_gram7_run0.bind (run row26397Orientation.signs 18 0x612060b990b621b5b9a5b184b264b0645293b083ba7395739273804360927532b041b4a8)) = box26397_8_gram7_run32 := by decide +kernel

private theorem box26397_8_gram7_run : box26397_8_gram6_left.bind (run row26397Orientation.signs 50 0x612060b990b621b5b9a5b184b264b0645293b083ba7395739273804360927532b041b4a873a8a497b387ba85b47584758574b964736475a3a7935293904275325432b4719640634073a9b4876394329471946094a7847584967492747364716476428471) = box26397_8_gram7_run32 :=
  run_from_eq row26397Orientation.signs 32 18 0x612060b990b621b5b9a5b184b264b0645293b083ba7395739273804360927532b041b4a873a8a497b387ba85b47584758574b964736475a3a7935293904275325432b4719640634073a9b4876394329471946094a7847584967492747364716476428471 box26397_8_gram7_run0_eq (box26397_8_gram7_run32_eq)

def box26397_8_gram7 : Tree 12 := .close 50 0x612060b990b621b5b9a5b184b264b0645293b083ba7395739273804360927532b041b4a873a8a497b387ba85b47584758574b964736475a3a7935293904275325432b4719640634073a9b4876394329471946094a7847584967492747364716476428471
private theorem box26397_8_gram7_checked : box26397_8_gram7.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box26397_8_gram7_run (by decide +kernel)

private def box26397_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram6_right.bind (run row26397Orientation.signs 17 0x54619041719470947584736465939042913284716340639471946094967492747642))).map Grid.toRows)
private def box26397_8_gram8_run0 : Option (Grid 12) := box26397_8_gram8_run0Rows.map Grid.ofRows
private theorem box26397_8_gram8_run0_eq : (box26397_8_gram6_right.bind (run row26397Orientation.signs 17 0x54619041719470947584736465939042913284716340639471946094967492747642)) = box26397_8_gram8_run0 := by decide +kernel

private theorem box26397_8_gram8_run : box26397_8_gram6_right.bind (run row26397Orientation.signs 17 0x54619041719470947584736465939042913284716340639471946094967492747642) = box26397_8_gram8_run0 :=
  box26397_8_gram8_run0_eq

private def box26397_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram8_run0 0 0 2 4 (-124949001949293) false).map Grid.toRows)
private def box26397_8_gram8_left : Option (Grid 12) := box26397_8_gram8_leftRows.map Grid.ofRows
private theorem box26397_8_gram8_left_eq : splitChild? row26397Orientation.signs box26397_8_gram8_run0 0 0 2 4 (-124949001949293) false = box26397_8_gram8_left := by decide +kernel

private def box26397_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram8_run0 0 0 2 4 (-124949001949293) true).map Grid.toRows)
private def box26397_8_gram8_right : Option (Grid 12) := box26397_8_gram8_rightRows.map Grid.ofRows
private theorem box26397_8_gram8_right_eq : splitChild? row26397Orientation.signs box26397_8_gram8_run0 0 0 2 4 (-124949001949293) true = box26397_8_gram8_right := by decide +kernel

private def box26397_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram8_left.bind (run row26397Orientation.signs 32 0x90b6b096b0955094b043b962b4629042b261b951b251b0519640954091405410b387b176b175b1657594219460949674927491747364529350937642904295327532543271327321924032402140))).map Grid.toRows)
private def box26397_8_gram9_run0 : Option (Grid 12) := box26397_8_gram9_run0Rows.map Grid.ofRows
private theorem box26397_8_gram9_run0_eq : (box26397_8_gram8_left.bind (run row26397Orientation.signs 32 0x90b6b096b0955094b043b962b4629042b261b951b251b0519640954091405410b387b176b175b1657594219460949674927491747364529350937642904295327532543271327321924032402140)) = box26397_8_gram9_run0 := by decide +kernel

private def box26397_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram9_run0.bind (run row26397Orientation.signs 7 0x90b6b096b0955094b043b962b462))).map Grid.toRows)
private def box26397_8_gram9_run32 : Option (Grid 12) := box26397_8_gram9_run32Rows.map Grid.ofRows
private theorem box26397_8_gram9_run32_eq : (box26397_8_gram9_run0.bind (run row26397Orientation.signs 7 0x90b6b096b0955094b043b962b462)) = box26397_8_gram9_run32 := by decide +kernel

private theorem box26397_8_gram9_run : box26397_8_gram8_left.bind (run row26397Orientation.signs 39 0x90b6b096b0955094b043b962b4629042b261b951b251b0519640954091405410b387b176b175b1657594219460949674927491747364529350937642904295327532543271327321924032402140) = box26397_8_gram9_run32 :=
  run_from_eq row26397Orientation.signs 32 7 0x90b6b096b0955094b043b962b4629042b261b951b251b0519640954091405410b387b176b175b1657594219460949674927491747364529350937642904295327532543271327321924032402140 box26397_8_gram9_run0_eq (box26397_8_gram9_run32_eq)

def box26397_8_gram9 : Tree 12 := .close 39 0x90b6b096b0955094b043b962b4629042b261b951b251b0519640954091405410b387b176b175b1657594219460949674927491747364529350937642904295327532543271327321924032402140
private theorem box26397_8_gram9_checked : box26397_8_gram9.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box26397_8_gram9_run (by decide +kernel)

private def box26397_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram8_right.bind (run row26397Orientation.signs 32 0x21b5b2645293b4603240b497b9a53264ba739532b061b0513290b96063406140b175b165b964736475a3a79352935093b0839042604275327132b471b38775946394329496749274736471648073607276427042))).map Grid.toRows)
private def box26397_8_gram10_run0 : Option (Grid 12) := box26397_8_gram10_run0Rows.map Grid.ofRows
private theorem box26397_8_gram10_run0_eq : (box26397_8_gram8_right.bind (run row26397Orientation.signs 32 0x21b5b2645293b4603240b497b9a53264ba739532b061b0513290b96063406140b175b165b964736475a3a79352935093b0839042604275327132b471b38775946394329496749274736471648073607276427042)) = box26397_8_gram10_run0 := by decide +kernel

private def box26397_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram10_run0.bind (run row26397Orientation.signs 10 0x21b5b2645293b4603240b497b9a53264ba739532))).map Grid.toRows)
private def box26397_8_gram10_run32 : Option (Grid 12) := box26397_8_gram10_run32Rows.map Grid.ofRows
private theorem box26397_8_gram10_run32_eq : (box26397_8_gram10_run0.bind (run row26397Orientation.signs 10 0x21b5b2645293b4603240b497b9a53264ba739532)) = box26397_8_gram10_run32 := by decide +kernel

private theorem box26397_8_gram10_run : box26397_8_gram8_right.bind (run row26397Orientation.signs 42 0x21b5b2645293b4603240b497b9a53264ba739532b061b0513290b96063406140b175b165b964736475a3a79352935093b0839042604275327132b471b38775946394329496749274736471648073607276427042) = box26397_8_gram10_run32 :=
  run_from_eq row26397Orientation.signs 32 10 0x21b5b2645293b4603240b497b9a53264ba739532b061b0513290b96063406140b175b165b964736475a3a79352935093b0839042604275327132b471b38775946394329496749274736471648073607276427042 box26397_8_gram10_run0_eq (box26397_8_gram10_run32_eq)

def box26397_8_gram10 : Tree 12 := .close 42 0x21b5b2645293b4603240b497b9a53264ba739532b061b0513290b96063406140b175b165b964736475a3a79352935093b0839042604275327132b471b38775946394329496749274736471648073607276427042
private theorem box26397_8_gram10_checked : box26397_8_gram10.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box26397_8_gram10_run (by decide +kernel)

def box26397_8_gram8 : Tree 12 := .split 17 0x54619041719470947584736465939042913284716340639471946094967492747642 2 4 (-124949001949293) box26397_8_gram9 box26397_8_gram10
private theorem box26397_8_gram8_checked : box26397_8_gram8.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box26397_8_gram8_run box26397_8_gram8_left_eq box26397_8_gram8_right_eq box26397_8_gram9_checked box26397_8_gram10_checked

def box26397_8_gram6 : Tree 12 := .split 9 0x529391326340639460949674927471647642 4 7 (-137782141837352) box26397_8_gram7 box26397_8_gram8
private theorem box26397_8_gram6_checked : box26397_8_gram6.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box26397_8_gram6_run box26397_8_gram6_left_eq box26397_8_gram6_right_eq box26397_8_gram7_checked box26397_8_gram8_checked

def box26397_8_gram4 : Tree 12 := .split 0 0x0 2 4 (-142714697077499) box26397_8_gram5 box26397_8_gram6
private theorem box26397_8_gram4_checked : box26397_8_gram4.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box26397_8_gram4_run box26397_8_gram4_left_eq box26397_8_gram4_right_eq box26397_8_gram5_checked box26397_8_gram6_checked

def box26397_8_gram2 : Tree 12 := .split 2 0x32402140 4 7 (-160892363325204) box26397_8_gram3 box26397_8_gram4
private theorem box26397_8_gram2_checked : box26397_8_gram2.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box26397_8_gram2_run box26397_8_gram2_left_eq box26397_8_gram2_right_eq box26397_8_gram3_checked box26397_8_gram4_checked

private theorem box26397_8_gram11_run : box26397_8_gram1_right.bind (run row26397Orientation.signs 0 0x0) = box26397_8_gram1_right :=
  run_from_zero row26397Orientation.signs 0 box26397_8_gram1_right

private def box26397_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram1_right 0 0 4 7 (-160892363325204) false).map Grid.toRows)
private def box26397_8_gram11_left : Option (Grid 12) := box26397_8_gram11_leftRows.map Grid.ofRows
private theorem box26397_8_gram11_left_eq : splitChild? row26397Orientation.signs box26397_8_gram1_right 0 0 4 7 (-160892363325204) false = box26397_8_gram11_left := by decide +kernel

private def box26397_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram1_right 0 0 4 7 (-160892363325204) true).map Grid.toRows)
private def box26397_8_gram11_right : Option (Grid 12) := box26397_8_gram11_rightRows.map Grid.ofRows
private theorem box26397_8_gram11_right_eq : splitChild? row26397Orientation.signs box26397_8_gram1_right 0 0 4 7 (-160892363325204) true = box26397_8_gram11_right := by decide +kernel

private def box26397_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram11_left.bind (run row26397Orientation.signs 3 0x704373a9a784))).map Grid.toRows)
private def box26397_8_gram12_run0 : Option (Grid 12) := box26397_8_gram12_run0Rows.map Grid.ofRows
private theorem box26397_8_gram12_run0_eq : (box26397_8_gram11_left.bind (run row26397Orientation.signs 3 0x704373a9a784)) = box26397_8_gram12_run0 := by decide +kernel

private theorem box26397_8_gram12_run : box26397_8_gram11_left.bind (run row26397Orientation.signs 3 0x704373a9a784) = box26397_8_gram12_run0 :=
  box26397_8_gram12_run0_eq

def box26397_8_gram12 : Tree 12 := .close 3 0x704373a9a784
private theorem box26397_8_gram12_checked : box26397_8_gram12.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box26397_8_gram12_run (by decide +kernel)

private theorem box26397_8_gram13_run : box26397_8_gram11_right.bind (run row26397Orientation.signs 0 0x0) = box26397_8_gram11_right :=
  run_from_zero row26397Orientation.signs 0 box26397_8_gram11_right

private def box26397_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram11_right 0 0 2 4 (-64707170609590) false).map Grid.toRows)
private def box26397_8_gram13_left : Option (Grid 12) := box26397_8_gram13_leftRows.map Grid.ofRows
private theorem box26397_8_gram13_left_eq : splitChild? row26397Orientation.signs box26397_8_gram11_right 0 0 2 4 (-64707170609590) false = box26397_8_gram13_left := by decide +kernel

private def box26397_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram11_right 0 0 2 4 (-64707170609590) true).map Grid.toRows)
private def box26397_8_gram13_right : Option (Grid 12) := box26397_8_gram13_rightRows.map Grid.ofRows
private theorem box26397_8_gram13_right_eq : splitChild? row26397Orientation.signs box26397_8_gram11_right 0 0 2 4 (-64707170609590) true = box26397_8_gram13_right := by decide +kernel

private theorem box26397_8_gram14_run : box26397_8_gram13_left.bind (run row26397Orientation.signs 0 0x0) = box26397_8_gram13_left :=
  run_from_zero row26397Orientation.signs 0 box26397_8_gram13_left

private def box26397_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram13_left 0 0 4 7 (-137782141837352) false).map Grid.toRows)
private def box26397_8_gram14_left : Option (Grid 12) := box26397_8_gram14_leftRows.map Grid.ofRows
private theorem box26397_8_gram14_left_eq : splitChild? row26397Orientation.signs box26397_8_gram13_left 0 0 4 7 (-137782141837352) false = box26397_8_gram14_left := by decide +kernel

private def box26397_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram13_left 0 0 4 7 (-137782141837352) true).map Grid.toRows)
private def box26397_8_gram14_right : Option (Grid 12) := box26397_8_gram14_rightRows.map Grid.ofRows
private theorem box26397_8_gram14_right_eq : splitChild? row26397Orientation.signs box26397_8_gram13_left 0 0 4 7 (-137782141837352) true = box26397_8_gram14_right := by decide +kernel

private def box26397_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram14_left.bind (run row26397Orientation.signs 32 0xb7a1ba51b14071bab4a8a1b7b1a7a1b5b1a584757194ba847184b0647593a1439132b041b4602160b7a8b4a873a8a497ba85b4758475857475a3a793b0838073607295327532703273643264b06163406140529360727042709475849042b387739463943294a7849674927484727642))).map Grid.toRows)
private def box26397_8_gram15_run0 : Option (Grid 12) := box26397_8_gram15_run0Rows.map Grid.ofRows
private theorem box26397_8_gram15_run0_eq : (box26397_8_gram14_left.bind (run row26397Orientation.signs 32 0xb7a1ba51b14071bab4a8a1b7b1a7a1b5b1a584757194ba847184b0647593a1439132b041b4602160b7a8b4a873a8a497ba85b4758475857475a3a793b0838073607295327532703273643264b06163406140529360727042709475849042b387739463943294a7849674927484727642)) = box26397_8_gram15_run0 := by decide +kernel

private def box26397_8_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram15_run0.bind (run row26397Orientation.signs 24 0xb7a1ba51b14071bab4a8a1b7b1a7a1b5b1a584757194ba847184b0647593a1439132b041b4602160b7a8b4a873a8a497))).map Grid.toRows)
private def box26397_8_gram15_run32 : Option (Grid 12) := box26397_8_gram15_run32Rows.map Grid.ofRows
private theorem box26397_8_gram15_run32_eq : (box26397_8_gram15_run0.bind (run row26397Orientation.signs 24 0xb7a1ba51b14071bab4a8a1b7b1a7a1b5b1a584757194ba847184b0647593a1439132b041b4602160b7a8b4a873a8a497)) = box26397_8_gram15_run32 := by decide +kernel

private theorem box26397_8_gram15_run : box26397_8_gram14_left.bind (run row26397Orientation.signs 56 0xb7a1ba51b14071bab4a8a1b7b1a7a1b5b1a584757194ba847184b0647593a1439132b041b4602160b7a8b4a873a8a497ba85b4758475857475a3a793b0838073607295327532703273643264b06163406140529360727042709475849042b387739463943294a7849674927484727642) = box26397_8_gram15_run32 :=
  run_from_eq row26397Orientation.signs 32 24 0xb7a1ba51b14071bab4a8a1b7b1a7a1b5b1a584757194ba847184b0647593a1439132b041b4602160b7a8b4a873a8a497ba85b4758475857475a3a793b0838073607295327532703273643264b06163406140529360727042709475849042b387739463943294a7849674927484727642 box26397_8_gram15_run0_eq (box26397_8_gram15_run32_eq)

def box26397_8_gram15 : Tree 12 := .close 56 0xb7a1ba51b14071bab4a8a1b7b1a7a1b5b1a584757194ba847184b0647593a1439132b041b4602160b7a8b4a873a8a497ba85b4758475857475a3a793b0838073607295327532703273643264b06163406140529360727042709475849042b387739463943294a7849674927484727642
private theorem box26397_8_gram15_checked : box26397_8_gram15.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box26397_8_gram15_run (by decide +kernel)

private def box26397_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram14_right.bind (run row26397Orientation.signs 26 0x718484717184847171848471b16571848471718465b18471b1657194709491646593904221606340a49763946094967492747642))).map Grid.toRows)
private def box26397_8_gram16_run0 : Option (Grid 12) := box26397_8_gram16_run0Rows.map Grid.ofRows
private theorem box26397_8_gram16_run0_eq : (box26397_8_gram14_right.bind (run row26397Orientation.signs 26 0x718484717184847171848471b16571848471718465b18471b1657194709491646593904221606340a49763946094967492747642)) = box26397_8_gram16_run0 := by decide +kernel

private theorem box26397_8_gram16_run : box26397_8_gram14_right.bind (run row26397Orientation.signs 26 0x718484717184847171848471b16571848471718465b18471b1657194709491646593904221606340a49763946094967492747642) = box26397_8_gram16_run0 :=
  box26397_8_gram16_run0_eq

private def box26397_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram16_run0 0 0 2 4 (-85945238715339) false).map Grid.toRows)
private def box26397_8_gram16_left : Option (Grid 12) := box26397_8_gram16_leftRows.map Grid.ofRows
private theorem box26397_8_gram16_left_eq : splitChild? row26397Orientation.signs box26397_8_gram16_run0 0 0 2 4 (-85945238715339) false = box26397_8_gram16_left := by decide +kernel

private def box26397_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram16_run0 0 0 2 4 (-85945238715339) true).map Grid.toRows)
private def box26397_8_gram16_right : Option (Grid 12) := box26397_8_gram16_rightRows.map Grid.ofRows
private theorem box26397_8_gram16_right_eq : splitChild? row26397Orientation.signs box26397_8_gram16_run0 0 0 2 4 (-85945238715339) true = box26397_8_gram16_right := by decide +kernel

private def box26397_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram16_left.bind (run row26397Orientation.signs 32 0xb0646042b0514231502121303210b497b9a55293b083ba7380739532b960964032402140b3872194b964736432649164b4716340714096749274b0746072764290427042))).map Grid.toRows)
private def box26397_8_gram17_run0 : Option (Grid 12) := box26397_8_gram17_run0Rows.map Grid.ofRows
private theorem box26397_8_gram17_run0_eq : (box26397_8_gram16_left.bind (run row26397Orientation.signs 32 0xb0646042b0514231502121303210b497b9a55293b083ba7380739532b960964032402140b3872194b964736432649164b4716340714096749274b0746072764290427042)) = box26397_8_gram17_run0 := by decide +kernel

private def box26397_8_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram17_run0.bind (run row26397Orientation.signs 2 0xb0646042))).map Grid.toRows)
private def box26397_8_gram17_run32 : Option (Grid 12) := box26397_8_gram17_run32Rows.map Grid.ofRows
private theorem box26397_8_gram17_run32_eq : (box26397_8_gram17_run0.bind (run row26397Orientation.signs 2 0xb0646042)) = box26397_8_gram17_run32 := by decide +kernel

private theorem box26397_8_gram17_run : box26397_8_gram16_left.bind (run row26397Orientation.signs 34 0xb0646042b0514231502121303210b497b9a55293b083ba7380739532b960964032402140b3872194b964736432649164b4716340714096749274b0746072764290427042) = box26397_8_gram17_run32 :=
  run_from_eq row26397Orientation.signs 32 2 0xb0646042b0514231502121303210b497b9a55293b083ba7380739532b960964032402140b3872194b964736432649164b4716340714096749274b0746072764290427042 box26397_8_gram17_run0_eq (box26397_8_gram17_run32_eq)

def box26397_8_gram17 : Tree 12 := .close 34 0xb0646042b0514231502121303210b497b9a55293b083ba7380739532b960964032402140b3872194b964736432649164b4716340714096749274b0746072764290427042
private theorem box26397_8_gram17_checked : box26397_8_gram17.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box26397_8_gram17_run (by decide +kernel)

private def box26397_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram16_right.bind (run row26397Orientation.signs 24 0x74b9b9a5ba7495a3a793b9629642934273429532b2614231b4603240214021303210b07621949274607276427042b471))).map Grid.toRows)
private def box26397_8_gram18_run0 : Option (Grid 12) := box26397_8_gram18_run0Rows.map Grid.ofRows
private theorem box26397_8_gram18_run0_eq : (box26397_8_gram16_right.bind (run row26397Orientation.signs 24 0x74b9b9a5ba7495a3a793b9629642934273429532b2614231b4603240214021303210b07621949274607276427042b471)) = box26397_8_gram18_run0 := by decide +kernel

private theorem box26397_8_gram18_run : box26397_8_gram16_right.bind (run row26397Orientation.signs 24 0x74b9b9a5ba7495a3a793b9629642934273429532b2614231b4603240214021303210b07621949274607276427042b471) = box26397_8_gram18_run0 :=
  box26397_8_gram18_run0_eq

def box26397_8_gram18 : Tree 12 := .close 24 0x74b9b9a5ba7495a3a793b9629642934273429532b2614231b4603240214021303210b07621949274607276427042b471
private theorem box26397_8_gram18_checked : box26397_8_gram18.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box26397_8_gram18_run (by decide +kernel)

def box26397_8_gram16 : Tree 12 := .split 26 0x718484717184847171848471b16571848471718465b18471b1657194709491646593904221606340a49763946094967492747642 2 4 (-85945238715339) box26397_8_gram17 box26397_8_gram18
private theorem box26397_8_gram16_checked : box26397_8_gram16.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box26397_8_gram16_run box26397_8_gram16_left_eq box26397_8_gram16_right_eq box26397_8_gram17_checked box26397_8_gram18_checked

def box26397_8_gram14 : Tree 12 := .split 0 0x0 4 7 (-137782141837352) box26397_8_gram15 box26397_8_gram16
private theorem box26397_8_gram14_checked : box26397_8_gram14.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box26397_8_gram14_run box26397_8_gram14_left_eq box26397_8_gram14_right_eq box26397_8_gram15_checked box26397_8_gram16_checked

private def box26397_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram13_right.bind (run row26397Orientation.signs 4 0x9042927470627642))).map Grid.toRows)
private def box26397_8_gram19_run0 : Option (Grid 12) := box26397_8_gram19_run0Rows.map Grid.ofRows
private theorem box26397_8_gram19_run0_eq : (box26397_8_gram13_right.bind (run row26397Orientation.signs 4 0x9042927470627642)) = box26397_8_gram19_run0 := by decide +kernel

private theorem box26397_8_gram19_run : box26397_8_gram13_right.bind (run row26397Orientation.signs 4 0x9042927470627642) = box26397_8_gram19_run0 :=
  box26397_8_gram19_run0_eq

private def box26397_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram19_run0 0 0 4 7 (-137782141837352) false).map Grid.toRows)
private def box26397_8_gram19_left : Option (Grid 12) := box26397_8_gram19_leftRows.map Grid.ofRows
private theorem box26397_8_gram19_left_eq : splitChild? row26397Orientation.signs box26397_8_gram19_run0 0 0 4 7 (-137782141837352) false = box26397_8_gram19_left := by decide +kernel

private def box26397_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram19_run0 0 0 4 7 (-137782141837352) true).map Grid.toRows)
private def box26397_8_gram19_right : Option (Grid 12) := box26397_8_gram19_rightRows.map Grid.ofRows
private theorem box26397_8_gram19_right_eq : splitChild? row26397Orientation.signs box26397_8_gram19_run0 0 0 4 7 (-137782141837352) true = box26397_8_gram19_right := by decide +kernel

private def box26397_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram19_left.bind (run row26397Orientation.signs 11 0x90749062704296407094609496749274907270627642))).map Grid.toRows)
private def box26397_8_gram20_run0 : Option (Grid 12) := box26397_8_gram20_run0Rows.map Grid.ofRows
private theorem box26397_8_gram20_run0_eq : (box26397_8_gram19_left.bind (run row26397Orientation.signs 11 0x90749062704296407094609496749274907270627642)) = box26397_8_gram20_run0 := by decide +kernel

private theorem box26397_8_gram20_run : box26397_8_gram19_left.bind (run row26397Orientation.signs 11 0x90749062704296407094609496749274907270627642) = box26397_8_gram20_run0 :=
  box26397_8_gram20_run0_eq

def box26397_8_gram20 : Tree 12 := .close 11 0x90749062704296407094609496749274907270627642
private theorem box26397_8_gram20_checked : box26397_8_gram20.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box26397_8_gram20_run (by decide +kernel)

private def box26397_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram19_right.bind (run row26397Orientation.signs 8 0x72407420709490629042609496749274))).map Grid.toRows)
private def box26397_8_gram21_run0 : Option (Grid 12) := box26397_8_gram21_run0Rows.map Grid.ofRows
private theorem box26397_8_gram21_run0_eq : (box26397_8_gram19_right.bind (run row26397Orientation.signs 8 0x72407420709490629042609496749274)) = box26397_8_gram21_run0 := by decide +kernel

private theorem box26397_8_gram21_run : box26397_8_gram19_right.bind (run row26397Orientation.signs 8 0x72407420709490629042609496749274) = box26397_8_gram21_run0 :=
  box26397_8_gram21_run0_eq

def box26397_8_gram21 : Tree 12 := .close 8 0x72407420709490629042609496749274
private theorem box26397_8_gram21_checked : box26397_8_gram21.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box26397_8_gram21_run (by decide +kernel)

def box26397_8_gram19 : Tree 12 := .split 4 0x9042927470627642 4 7 (-137782141837352) box26397_8_gram20 box26397_8_gram21
private theorem box26397_8_gram19_checked : box26397_8_gram19.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box26397_8_gram19_run box26397_8_gram19_left_eq box26397_8_gram19_right_eq box26397_8_gram20_checked box26397_8_gram21_checked

def box26397_8_gram13 : Tree 12 := .split 0 0x0 2 4 (-64707170609590) box26397_8_gram14 box26397_8_gram19
private theorem box26397_8_gram13_checked : box26397_8_gram13.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box26397_8_gram13_run box26397_8_gram13_left_eq box26397_8_gram13_right_eq box26397_8_gram14_checked box26397_8_gram19_checked

def box26397_8_gram11 : Tree 12 := .split 0 0x0 4 7 (-160892363325204) box26397_8_gram12 box26397_8_gram13
private theorem box26397_8_gram11_checked : box26397_8_gram11.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box26397_8_gram11_run box26397_8_gram11_left_eq box26397_8_gram11_right_eq box26397_8_gram12_checked box26397_8_gram13_checked

def box26397_8_gram1 : Tree 12 := .split 1 0xa784 2 4 (-107183306821087) box26397_8_gram2 box26397_8_gram11
theorem box26397_8_gram1_checked : box26397_8_gram1.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box26397_8_gram1_run box26397_8_gram1_left_eq box26397_8_gram1_right_eq box26397_8_gram2_checked box26397_8_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
