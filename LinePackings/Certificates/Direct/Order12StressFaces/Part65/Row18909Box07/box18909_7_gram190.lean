module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.Bounds

/-! # Gram checks for row 18909 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_7_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram189_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
private def box18909_7_gram190_run0 : Option (Grid 12) := box18909_7_gram190_run0Rows.map Grid.ofRows
private theorem box18909_7_gram190_run0_eq : (box18909_7_gram189_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_7_gram190_run0 := by decide +kernel

private theorem box18909_7_gram190_run : box18909_7_gram189_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_7_gram190_run0 :=
  box18909_7_gram190_run0_eq

private def box18909_7_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram190_run0 0 0 5 9 (94538186366529) false).map Grid.toRows)
private def box18909_7_gram190_left : Option (Grid 12) := box18909_7_gram190_leftRows.map Grid.ofRows
private theorem box18909_7_gram190_left_eq : splitChild? row18909Orientation.signs box18909_7_gram190_run0 0 0 5 9 (94538186366529) false = box18909_7_gram190_left := by decide +kernel

private def box18909_7_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram190_run0 0 0 5 9 (94538186366529) true).map Grid.toRows)
private def box18909_7_gram190_right : Option (Grid 12) := box18909_7_gram190_rightRows.map Grid.ofRows
private theorem box18909_7_gram190_right_eq : splitChild? row18909Orientation.signs box18909_7_gram190_run0 0 0 5 9 (94538186366529) true = box18909_7_gram190_right := by decide +kernel

private theorem box18909_7_gram191_run : box18909_7_gram190_left.bind (run row18909Orientation.signs 0 0x0) = box18909_7_gram190_left :=
  run_from_zero row18909Orientation.signs 0 box18909_7_gram190_left

private def box18909_7_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram190_left 0 0 1 9 (110238884498765) false).map Grid.toRows)
private def box18909_7_gram191_left : Option (Grid 12) := box18909_7_gram191_leftRows.map Grid.ofRows
private theorem box18909_7_gram191_left_eq : splitChild? row18909Orientation.signs box18909_7_gram190_left 0 0 1 9 (110238884498765) false = box18909_7_gram191_left := by decide +kernel

private def box18909_7_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram190_left 0 0 1 9 (110238884498765) true).map Grid.toRows)
private def box18909_7_gram191_right : Option (Grid 12) := box18909_7_gram191_rightRows.map Grid.ofRows
private theorem box18909_7_gram191_right_eq : splitChild? row18909Orientation.signs box18909_7_gram190_left 0 0 1 9 (110238884498765) true = box18909_7_gram191_right := by decide +kernel

private def box18909_7_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram191_left.bind (run row18909Orientation.signs 7 0x6593639043516194549143919051))).map Grid.toRows)
private def box18909_7_gram192_run0 : Option (Grid 12) := box18909_7_gram192_run0Rows.map Grid.ofRows
private theorem box18909_7_gram192_run0_eq : (box18909_7_gram191_left.bind (run row18909Orientation.signs 7 0x6593639043516194549143919051)) = box18909_7_gram192_run0 := by decide +kernel

private theorem box18909_7_gram192_run : box18909_7_gram191_left.bind (run row18909Orientation.signs 7 0x6593639043516194549143919051) = box18909_7_gram192_run0 :=
  box18909_7_gram192_run0_eq

private def box18909_7_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram192_run0 0 0 3 9 (-90745389818229) false).map Grid.toRows)
private def box18909_7_gram192_left : Option (Grid 12) := box18909_7_gram192_leftRows.map Grid.ofRows
private theorem box18909_7_gram192_left_eq : splitChild? row18909Orientation.signs box18909_7_gram192_run0 0 0 3 9 (-90745389818229) false = box18909_7_gram192_left := by decide +kernel

private def box18909_7_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram192_run0 0 0 3 9 (-90745389818229) true).map Grid.toRows)
private def box18909_7_gram192_right : Option (Grid 12) := box18909_7_gram192_rightRows.map Grid.ofRows
private theorem box18909_7_gram192_right_eq : splitChild? row18909Orientation.signs box18909_7_gram192_run0 0 0 3 9 (-90745389818229) true = box18909_7_gram192_right := by decide +kernel

private def box18909_7_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram192_left.bind (run row18909Orientation.signs 12 0x504250314031429664539253425365326391539143919531))).map Grid.toRows)
private def box18909_7_gram193_run0 : Option (Grid 12) := box18909_7_gram193_run0Rows.map Grid.ofRows
private theorem box18909_7_gram193_run0_eq : (box18909_7_gram192_left.bind (run row18909Orientation.signs 12 0x504250314031429664539253425365326391539143919531)) = box18909_7_gram193_run0 := by decide +kernel

private theorem box18909_7_gram193_run : box18909_7_gram192_left.bind (run row18909Orientation.signs 12 0x504250314031429664539253425365326391539143919531) = box18909_7_gram193_run0 :=
  box18909_7_gram193_run0_eq

def box18909_7_gram193 : Tree 12 := .close 12 0x504250314031429664539253425365326391539143919531
private theorem box18909_7_gram193_checked : box18909_7_gram193.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram192_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram193_run (by decide +kernel)

private def box18909_7_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram192_right.bind (run row18909Orientation.signs 22 0x9261213032102196619561946453925361526532639163906194645360526532503132106593215353916390))).map Grid.toRows)
private def box18909_7_gram194_run0 : Option (Grid 12) := box18909_7_gram194_run0Rows.map Grid.ofRows
private theorem box18909_7_gram194_run0_eq : (box18909_7_gram192_right.bind (run row18909Orientation.signs 22 0x9261213032102196619561946453925361526532639163906194645360526532503132106593215353916390)) = box18909_7_gram194_run0 := by decide +kernel

private theorem box18909_7_gram194_run : box18909_7_gram192_right.bind (run row18909Orientation.signs 22 0x9261213032102196619561946453925361526532639163906194645360526532503132106593215353916390) = box18909_7_gram194_run0 :=
  box18909_7_gram194_run0_eq

def box18909_7_gram194 : Tree 12 := .close 22 0x9261213032102196619561946453925361526532639163906194645360526532503132106593215353916390
private theorem box18909_7_gram194_checked : box18909_7_gram194.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram192_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram194_run (by decide +kernel)

def box18909_7_gram192 : Tree 12 := .split 7 0x6593639043516194549143919051 3 9 (-90745389818229) box18909_7_gram193 box18909_7_gram194
private theorem box18909_7_gram192_checked : box18909_7_gram192.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram191_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram192_run box18909_7_gram192_left_eq box18909_7_gram192_right_eq box18909_7_gram193_checked box18909_7_gram194_checked

private def box18909_7_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram191_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_7_gram195_run0 : Option (Grid 12) := box18909_7_gram195_run0Rows.map Grid.ofRows
private theorem box18909_7_gram195_run0_eq : (box18909_7_gram191_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_7_gram195_run0 := by decide +kernel

private theorem box18909_7_gram195_run : box18909_7_gram191_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_7_gram195_run0 :=
  box18909_7_gram195_run0_eq

def box18909_7_gram195 : Tree 12 := .close 1 0x9531
private theorem box18909_7_gram195_checked : box18909_7_gram195.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram191_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram195_run (by decide +kernel)

def box18909_7_gram191 : Tree 12 := .split 0 0x0 1 9 (110238884498765) box18909_7_gram192 box18909_7_gram195
private theorem box18909_7_gram191_checked : box18909_7_gram191.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram190_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram191_run box18909_7_gram191_left_eq box18909_7_gram191_right_eq box18909_7_gram192_checked box18909_7_gram195_checked

private theorem box18909_7_gram196_run : box18909_7_gram190_right.bind (run row18909Orientation.signs 0 0x0) = box18909_7_gram190_right :=
  run_from_zero row18909Orientation.signs 0 box18909_7_gram190_right

private def box18909_7_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram190_right 0 0 1 9 (110805025951411) false).map Grid.toRows)
private def box18909_7_gram196_left : Option (Grid 12) := box18909_7_gram196_leftRows.map Grid.ofRows
private theorem box18909_7_gram196_left_eq : splitChild? row18909Orientation.signs box18909_7_gram190_right 0 0 1 9 (110805025951411) false = box18909_7_gram196_left := by decide +kernel

private def box18909_7_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram190_right 0 0 1 9 (110805025951411) true).map Grid.toRows)
private def box18909_7_gram196_right : Option (Grid 12) := box18909_7_gram196_rightRows.map Grid.ofRows
private theorem box18909_7_gram196_right_eq : splitChild? row18909Orientation.signs box18909_7_gram190_right 0 0 1 9 (110805025951411) true = box18909_7_gram196_right := by decide +kernel

private def box18909_7_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram196_left.bind (run row18909Orientation.signs 6 0x435175416594549143919051))).map Grid.toRows)
private def box18909_7_gram197_run0 : Option (Grid 12) := box18909_7_gram197_run0Rows.map Grid.ofRows
private theorem box18909_7_gram197_run0_eq : (box18909_7_gram196_left.bind (run row18909Orientation.signs 6 0x435175416594549143919051)) = box18909_7_gram197_run0 := by decide +kernel

private theorem box18909_7_gram197_run : box18909_7_gram196_left.bind (run row18909Orientation.signs 6 0x435175416594549143919051) = box18909_7_gram197_run0 :=
  box18909_7_gram197_run0_eq

private def box18909_7_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram197_run0 0 0 3 9 (-90745389818229) false).map Grid.toRows)
private def box18909_7_gram197_left : Option (Grid 12) := box18909_7_gram197_leftRows.map Grid.ofRows
private theorem box18909_7_gram197_left_eq : splitChild? row18909Orientation.signs box18909_7_gram197_run0 0 0 3 9 (-90745389818229) false = box18909_7_gram197_left := by decide +kernel

private def box18909_7_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram197_run0 0 0 3 9 (-90745389818229) true).map Grid.toRows)
private def box18909_7_gram197_right : Option (Grid 12) := box18909_7_gram197_rightRows.map Grid.ofRows
private theorem box18909_7_gram197_right_eq : splitChild? row18909Orientation.signs box18909_7_gram197_run0 0 0 3 9 (-90745389818229) true = box18909_7_gram197_right := by decide +kernel

private def box18909_7_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram197_left.bind (run row18909Orientation.signs 15 0x61946453215363916194645365326390605250315341a397639743919031))).map Grid.toRows)
private def box18909_7_gram198_run0 : Option (Grid 12) := box18909_7_gram198_run0Rows.map Grid.ofRows
private theorem box18909_7_gram198_run0_eq : (box18909_7_gram197_left.bind (run row18909Orientation.signs 15 0x61946453215363916194645365326390605250315341a397639743919031)) = box18909_7_gram198_run0 := by decide +kernel

private theorem box18909_7_gram198_run : box18909_7_gram197_left.bind (run row18909Orientation.signs 15 0x61946453215363916194645365326390605250315341a397639743919031) = box18909_7_gram198_run0 :=
  box18909_7_gram198_run0_eq

private def box18909_7_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram198_run0 0 0 5 9 (112186069131177) false).map Grid.toRows)
private def box18909_7_gram198_left : Option (Grid 12) := box18909_7_gram198_leftRows.map Grid.ofRows
private theorem box18909_7_gram198_left_eq : splitChild? row18909Orientation.signs box18909_7_gram198_run0 0 0 5 9 (112186069131177) false = box18909_7_gram198_left := by decide +kernel

private def box18909_7_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram198_run0 0 0 5 9 (112186069131177) true).map Grid.toRows)
private def box18909_7_gram198_right : Option (Grid 12) := box18909_7_gram198_rightRows.map Grid.ofRows
private theorem box18909_7_gram198_right_eq : splitChild? row18909Orientation.signs box18909_7_gram198_run0 0 0 5 9 (112186069131177) true = box18909_7_gram198_right := by decide +kernel

private def box18909_7_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram198_left.bind (run row18909Orientation.signs 32 0x219692a5619591656194a293a95353626532659163919261645132102196a39563956195a9756194759364539253615265326391435175415341639032106194609364532153549163915391905121303210))).map Grid.toRows)
private def box18909_7_gram199_run0 : Option (Grid 12) := box18909_7_gram199_run0Rows.map Grid.ofRows
private theorem box18909_7_gram199_run0_eq : (box18909_7_gram198_left.bind (run row18909Orientation.signs 32 0x219692a5619591656194a293a95353626532659163919261645132102196a39563956195a9756194759364539253615265326391435175415341639032106194609364532153549163915391905121303210)) = box18909_7_gram199_run0 := by decide +kernel

private def box18909_7_gram199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram199_run0.bind (run row18909Orientation.signs 9 0x219692a5619591656194a293a95353626532))).map Grid.toRows)
private def box18909_7_gram199_run32 : Option (Grid 12) := box18909_7_gram199_run32Rows.map Grid.ofRows
private theorem box18909_7_gram199_run32_eq : (box18909_7_gram199_run0.bind (run row18909Orientation.signs 9 0x219692a5619591656194a293a95353626532)) = box18909_7_gram199_run32 := by decide +kernel

private theorem box18909_7_gram199_run : box18909_7_gram198_left.bind (run row18909Orientation.signs 41 0x219692a5619591656194a293a95353626532659163919261645132102196a39563956195a9756194759364539253615265326391435175415341639032106194609364532153549163915391905121303210) = box18909_7_gram199_run32 :=
  run_from_eq row18909Orientation.signs 32 9 0x219692a5619591656194a293a95353626532659163919261645132102196a39563956195a9756194759364539253615265326391435175415341639032106194609364532153549163915391905121303210 box18909_7_gram199_run0_eq (box18909_7_gram199_run32_eq)

def box18909_7_gram199 : Tree 12 := .close 41 0x219692a5619591656194a293a95353626532659163919261645132102196a39563956195a9756194759364539253615265326391435175415341639032106194609364532153549163915391905121303210
private theorem box18909_7_gram199_checked : box18909_7_gram199.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram198_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram199_run (by decide +kernel)

private def box18909_7_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram198_right.bind (run row18909Orientation.signs 32 0x5061605165106194645361526052653260515031639053976194605275a1645150315397a195a975619464536152653275a1639163903210a195a9756194759360936453549163919051))).map Grid.toRows)
private def box18909_7_gram200_run0 : Option (Grid 12) := box18909_7_gram200_run0Rows.map Grid.ofRows
private theorem box18909_7_gram200_run0_eq : (box18909_7_gram198_right.bind (run row18909Orientation.signs 32 0x5061605165106194645361526052653260515031639053976194605275a1645150315397a195a975619464536152653275a1639163903210a195a9756194759360936453549163919051)) = box18909_7_gram200_run0 := by decide +kernel

private def box18909_7_gram200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram200_run0.bind (run row18909Orientation.signs 5 0x50616051651061946453))).map Grid.toRows)
private def box18909_7_gram200_run32 : Option (Grid 12) := box18909_7_gram200_run32Rows.map Grid.ofRows
private theorem box18909_7_gram200_run32_eq : (box18909_7_gram200_run0.bind (run row18909Orientation.signs 5 0x50616051651061946453)) = box18909_7_gram200_run32 := by decide +kernel

private theorem box18909_7_gram200_run : box18909_7_gram198_right.bind (run row18909Orientation.signs 37 0x5061605165106194645361526052653260515031639053976194605275a1645150315397a195a975619464536152653275a1639163903210a195a9756194759360936453549163919051) = box18909_7_gram200_run32 :=
  run_from_eq row18909Orientation.signs 32 5 0x5061605165106194645361526052653260515031639053976194605275a1645150315397a195a975619464536152653275a1639163903210a195a9756194759360936453549163919051 box18909_7_gram200_run0_eq (box18909_7_gram200_run32_eq)

def box18909_7_gram200 : Tree 12 := .close 37 0x5061605165106194645361526052653260515031639053976194605275a1645150315397a195a975619464536152653275a1639163903210a195a9756194759360936453549163919051
private theorem box18909_7_gram200_checked : box18909_7_gram200.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram198_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram200_run (by decide +kernel)

def box18909_7_gram198 : Tree 12 := .split 15 0x61946453215363916194645365326390605250315341a397639743919031 5 9 (112186069131177) box18909_7_gram199 box18909_7_gram200
private theorem box18909_7_gram198_checked : box18909_7_gram198.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram197_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram198_run box18909_7_gram198_left_eq box18909_7_gram198_right_eq box18909_7_gram199_checked box18909_7_gram200_checked

private def box18909_7_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram197_right.bind (run row18909Orientation.signs 1 0x9031))).map Grid.toRows)
private def box18909_7_gram201_run0 : Option (Grid 12) := box18909_7_gram201_run0Rows.map Grid.ofRows
private theorem box18909_7_gram201_run0_eq : (box18909_7_gram197_right.bind (run row18909Orientation.signs 1 0x9031)) = box18909_7_gram201_run0 := by decide +kernel

private theorem box18909_7_gram201_run : box18909_7_gram197_right.bind (run row18909Orientation.signs 1 0x9031) = box18909_7_gram201_run0 :=
  box18909_7_gram201_run0_eq

private def box18909_7_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram201_run0 0 0 5 9 (112186069131177) false).map Grid.toRows)
private def box18909_7_gram201_left : Option (Grid 12) := box18909_7_gram201_leftRows.map Grid.ofRows
private theorem box18909_7_gram201_left_eq : splitChild? row18909Orientation.signs box18909_7_gram201_run0 0 0 5 9 (112186069131177) false = box18909_7_gram201_left := by decide +kernel

private def box18909_7_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram201_run0 0 0 5 9 (112186069131177) true).map Grid.toRows)
private def box18909_7_gram201_right : Option (Grid 12) := box18909_7_gram201_rightRows.map Grid.ofRows
private theorem box18909_7_gram201_right_eq : splitChild? row18909Orientation.signs box18909_7_gram201_run0 0 0 5 9 (112186069131177) true = box18909_7_gram201_right := by decide +kernel

private def box18909_7_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram201_left.bind (run row18909Orientation.signs 32 0x3120329621966395925353626152653265916321213032102196619561946532645163906195619464536152653263916051619464536152653263916194645365326391619464536532435163906395925354919051))).map Grid.toRows)
private def box18909_7_gram202_run0 : Option (Grid 12) := box18909_7_gram202_run0Rows.map Grid.ofRows
private theorem box18909_7_gram202_run0_eq : (box18909_7_gram201_left.bind (run row18909Orientation.signs 32 0x3120329621966395925353626152653265916321213032102196619561946532645163906195619464536152653263916051619464536152653263916194645365326391619464536532435163906395925354919051)) = box18909_7_gram202_run0 := by decide +kernel

private def box18909_7_gram202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram202_run0.bind (run row18909Orientation.signs 11 0x31203296219663959253536261526532659163212130))).map Grid.toRows)
private def box18909_7_gram202_run32 : Option (Grid 12) := box18909_7_gram202_run32Rows.map Grid.ofRows
private theorem box18909_7_gram202_run32_eq : (box18909_7_gram202_run0.bind (run row18909Orientation.signs 11 0x31203296219663959253536261526532659163212130)) = box18909_7_gram202_run32 := by decide +kernel

private theorem box18909_7_gram202_run : box18909_7_gram201_left.bind (run row18909Orientation.signs 43 0x3120329621966395925353626152653265916321213032102196619561946532645163906195619464536152653263916051619464536152653263916194645365326391619464536532435163906395925354919051) = box18909_7_gram202_run32 :=
  run_from_eq row18909Orientation.signs 32 11 0x3120329621966395925353626152653265916321213032102196619561946532645163906195619464536152653263916051619464536152653263916194645365326391619464536532435163906395925354919051 box18909_7_gram202_run0_eq (box18909_7_gram202_run32_eq)

def box18909_7_gram202 : Tree 12 := .close 43 0x3120329621966395925353626152653265916321213032102196619561946532645163906195619464536152653263916051619464536152653263916194645365326391619464536532435163906395925354919051
private theorem box18909_7_gram202_checked : box18909_7_gram202.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram201_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram202_run (by decide +kernel)

private def box18909_7_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram201_right.bind (run row18909Orientation.signs 8 0x6395a195a9757593925375a19051a195))).map Grid.toRows)
private def box18909_7_gram203_run0 : Option (Grid 12) := box18909_7_gram203_run0Rows.map Grid.ofRows
private theorem box18909_7_gram203_run0_eq : (box18909_7_gram201_right.bind (run row18909Orientation.signs 8 0x6395a195a9757593925375a19051a195)) = box18909_7_gram203_run0 := by decide +kernel

private theorem box18909_7_gram203_run : box18909_7_gram201_right.bind (run row18909Orientation.signs 8 0x6395a195a9757593925375a19051a195) = box18909_7_gram203_run0 :=
  box18909_7_gram203_run0_eq

private def box18909_7_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram203_run0 0 0 1 9 (96565337299302) false).map Grid.toRows)
private def box18909_7_gram203_left : Option (Grid 12) := box18909_7_gram203_leftRows.map Grid.ofRows
private theorem box18909_7_gram203_left_eq : splitChild? row18909Orientation.signs box18909_7_gram203_run0 0 0 1 9 (96565337299302) false = box18909_7_gram203_left := by decide +kernel

private def box18909_7_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram203_run0 0 0 1 9 (96565337299302) true).map Grid.toRows)
private def box18909_7_gram203_right : Option (Grid 12) := box18909_7_gram203_rightRows.map Grid.ofRows
private theorem box18909_7_gram203_right_eq : splitChild? row18909Orientation.signs box18909_7_gram203_run0 0 0 1 9 (96565337299302) true = box18909_7_gram203_right := by decide +kernel

private def box18909_7_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram203_left.bind (run row18909Orientation.signs 32 0x605260a16591a621a021502121306120a2103210219692a5619461526052653260a1a6916391a971a271a9516451a0315031a3975397a395a195619464536152a052653275a16391a971a271a9516390a19561947293719364536532549143917291a971725190316390))).map Grid.toRows)
private def box18909_7_gram204_run0 : Option (Grid 12) := box18909_7_gram204_run0Rows.map Grid.ofRows
private theorem box18909_7_gram204_run0_eq : (box18909_7_gram203_left.bind (run row18909Orientation.signs 32 0x605260a16591a621a021502121306120a2103210219692a5619461526052653260a1a6916391a971a271a9516451a0315031a3975397a395a195619464536152a052653275a16391a971a271a9516390a19561947293719364536532549143917291a971725190316390)) = box18909_7_gram204_run0 := by decide +kernel

private def box18909_7_gram204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram204_run0.bind (run row18909Orientation.signs 21 0x605260a16591a621a021502121306120a2103210219692a5619461526052653260a1a6916391a971a271))).map Grid.toRows)
private def box18909_7_gram204_run32 : Option (Grid 12) := box18909_7_gram204_run32Rows.map Grid.ofRows
private theorem box18909_7_gram204_run32_eq : (box18909_7_gram204_run0.bind (run row18909Orientation.signs 21 0x605260a16591a621a021502121306120a2103210219692a5619461526052653260a1a6916391a971a271)) = box18909_7_gram204_run32 := by decide +kernel

private theorem box18909_7_gram204_run : box18909_7_gram203_left.bind (run row18909Orientation.signs 53 0x605260a16591a621a021502121306120a2103210219692a5619461526052653260a1a6916391a971a271a9516451a0315031a3975397a395a195619464536152a052653275a16391a971a271a9516390a19561947293719364536532549143917291a971725190316390) = box18909_7_gram204_run32 :=
  run_from_eq row18909Orientation.signs 32 21 0x605260a16591a621a021502121306120a2103210219692a5619461526052653260a1a6916391a971a271a9516451a0315031a3975397a395a195619464536152a052653275a16391a971a271a9516390a19561947293719364536532549143917291a971725190316390 box18909_7_gram204_run0_eq (box18909_7_gram204_run32_eq)

def box18909_7_gram204 : Tree 12 := .close 53 0x605260a16591a621a021502121306120a2103210219692a5619461526052653260a1a6916391a971a271a9516451a0315031a3975397a395a195619464536152a052653275a16391a971a271a9516390a19561947293719364536532549143917291a971725190316390
private theorem box18909_7_gram204_checked : box18909_7_gram204.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram203_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram204_run (by decide +kernel)

private def box18909_7_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram203_right.bind (run row18909Orientation.signs 32 0x42104296219640969263906392534253905360534053536250626152605265326591639160516390329061945062615260526532649192616051503163902130321061946093645321536152653263915341639061946453653254914391905190316390))).map Grid.toRows)
private def box18909_7_gram205_run0 : Option (Grid 12) := box18909_7_gram205_run0Rows.map Grid.ofRows
private theorem box18909_7_gram205_run0_eq : (box18909_7_gram203_right.bind (run row18909Orientation.signs 32 0x42104296219640969263906392534253905360534053536250626152605265326591639160516390329061945062615260526532649192616051503163902130321061946093645321536152653263915341639061946453653254914391905190316390)) = box18909_7_gram205_run0 := by decide +kernel

private def box18909_7_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram205_run0.bind (run row18909Orientation.signs 18 0x421042962196409692639063925342539053605340535362506261526052653265916391))).map Grid.toRows)
private def box18909_7_gram205_run32 : Option (Grid 12) := box18909_7_gram205_run32Rows.map Grid.ofRows
private theorem box18909_7_gram205_run32_eq : (box18909_7_gram205_run0.bind (run row18909Orientation.signs 18 0x421042962196409692639063925342539053605340535362506261526052653265916391)) = box18909_7_gram205_run32 := by decide +kernel

private theorem box18909_7_gram205_run : box18909_7_gram203_right.bind (run row18909Orientation.signs 50 0x42104296219640969263906392534253905360534053536250626152605265326591639160516390329061945062615260526532649192616051503163902130321061946093645321536152653263915341639061946453653254914391905190316390) = box18909_7_gram205_run32 :=
  run_from_eq row18909Orientation.signs 32 18 0x42104296219640969263906392534253905360534053536250626152605265326591639160516390329061945062615260526532649192616051503163902130321061946093645321536152653263915341639061946453653254914391905190316390 box18909_7_gram205_run0_eq (box18909_7_gram205_run32_eq)

def box18909_7_gram205 : Tree 12 := .close 50 0x42104296219640969263906392534253905360534053536250626152605265326591639160516390329061945062615260526532649192616051503163902130321061946093645321536152653263915341639061946453653254914391905190316390
private theorem box18909_7_gram205_checked : box18909_7_gram205.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram203_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram205_run (by decide +kernel)

def box18909_7_gram203 : Tree 12 := .split 8 0x6395a195a9757593925375a19051a195 1 9 (96565337299302) box18909_7_gram204 box18909_7_gram205
private theorem box18909_7_gram203_checked : box18909_7_gram203.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram201_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram203_run box18909_7_gram203_left_eq box18909_7_gram203_right_eq box18909_7_gram204_checked box18909_7_gram205_checked

def box18909_7_gram201 : Tree 12 := .split 1 0x9031 5 9 (112186069131177) box18909_7_gram202 box18909_7_gram203
private theorem box18909_7_gram201_checked : box18909_7_gram201.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram197_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram201_run box18909_7_gram201_left_eq box18909_7_gram201_right_eq box18909_7_gram202_checked box18909_7_gram203_checked

def box18909_7_gram197 : Tree 12 := .split 6 0x435175416594549143919051 3 9 (-90745389818229) box18909_7_gram198 box18909_7_gram201
private theorem box18909_7_gram197_checked : box18909_7_gram197.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram196_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram197_run box18909_7_gram197_left_eq box18909_7_gram197_right_eq box18909_7_gram198_checked box18909_7_gram201_checked

private def box18909_7_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram196_right.bind (run row18909Orientation.signs 32 0x605353625062605265916391605153415031619491746453615265327491639163902130321061949174645321536052653274915491439193514351905153419031503163902130321063959174215374915491439193519051534165947194917474915491439195319031))).map Grid.toRows)
private def box18909_7_gram206_run0 : Option (Grid 12) := box18909_7_gram206_run0Rows.map Grid.ofRows
private theorem box18909_7_gram206_run0_eq : (box18909_7_gram196_right.bind (run row18909Orientation.signs 32 0x605353625062605265916391605153415031619491746453615265327491639163902130321061949174645321536052653274915491439193514351905153419031503163902130321063959174215374915491439193519051534165947194917474915491439195319031)) = box18909_7_gram206_run0 := by decide +kernel

private def box18909_7_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram206_run0.bind (run row18909Orientation.signs 22 0x6053536250626052659163916051534150316194917464536152653274916391639021303210619491746453))).map Grid.toRows)
private def box18909_7_gram206_run32 : Option (Grid 12) := box18909_7_gram206_run32Rows.map Grid.ofRows
private theorem box18909_7_gram206_run32_eq : (box18909_7_gram206_run0.bind (run row18909Orientation.signs 22 0x6053536250626052659163916051534150316194917464536152653274916391639021303210619491746453)) = box18909_7_gram206_run32 := by decide +kernel

private theorem box18909_7_gram206_run : box18909_7_gram196_right.bind (run row18909Orientation.signs 54 0x605353625062605265916391605153415031619491746453615265327491639163902130321061949174645321536052653274915491439193514351905153419031503163902130321063959174215374915491439193519051534165947194917474915491439195319031) = box18909_7_gram206_run32 :=
  run_from_eq row18909Orientation.signs 32 22 0x605353625062605265916391605153415031619491746453615265327491639163902130321061949174645321536052653274915491439193514351905153419031503163902130321063959174215374915491439193519051534165947194917474915491439195319031 box18909_7_gram206_run0_eq (box18909_7_gram206_run32_eq)

def box18909_7_gram206 : Tree 12 := .close 54 0x605353625062605265916391605153415031619491746453615265327491639163902130321061949174645321536052653274915491439193514351905153419031503163902130321063959174215374915491439193519051534165947194917474915491439195319031
private theorem box18909_7_gram206_checked : box18909_7_gram206.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram196_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram206_run (by decide +kernel)

def box18909_7_gram196 : Tree 12 := .split 0 0x0 1 9 (110805025951411) box18909_7_gram197 box18909_7_gram206
private theorem box18909_7_gram196_checked : box18909_7_gram196.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram190_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram196_run box18909_7_gram196_left_eq box18909_7_gram196_right_eq box18909_7_gram197_checked box18909_7_gram206_checked

def box18909_7_gram190 : Tree 12 := .split 1 0x6397 5 9 (94538186366529) box18909_7_gram191 box18909_7_gram196
theorem box18909_7_gram190_checked : box18909_7_gram190.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram189_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram190_run box18909_7_gram190_left_eq box18909_7_gram190_right_eq box18909_7_gram191_checked box18909_7_gram196_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
