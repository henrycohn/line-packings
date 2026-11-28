module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_7_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram573_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_7_gram574_run0 : Option (Grid 12) := box27686_7_gram574_run0Rows.map Grid.ofRows
private theorem box27686_7_gram574_run0_eq : (box27686_7_gram573_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_7_gram574_run0 := by decide +kernel

private theorem box27686_7_gram574_run : box27686_7_gram573_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_7_gram574_run0 :=
  box27686_7_gram574_run0_eq

private def box27686_7_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram574_run0 0 0 1 10 (87828585099816) false).map Grid.toRows)
private def box27686_7_gram574_left : Option (Grid 12) := box27686_7_gram574_leftRows.map Grid.ofRows
private theorem box27686_7_gram574_left_eq : splitChild? row27686Orientation.signs box27686_7_gram574_run0 0 0 1 10 (87828585099816) false = box27686_7_gram574_left := by decide +kernel

private def box27686_7_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram574_run0 0 0 1 10 (87828585099816) true).map Grid.toRows)
private def box27686_7_gram574_right : Option (Grid 12) := box27686_7_gram574_rightRows.map Grid.ofRows
private theorem box27686_7_gram574_right_eq : splitChild? row27686Orientation.signs box27686_7_gram574_run0 0 0 1 10 (87828585099816) true = box27686_7_gram574_right := by decide +kernel

private def box27686_7_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram574_left.bind (run row27686Orientation.signs 31 0x8174817387a1849098109174819397839173807387a1879140819871973190318490918098109174819397839180981091749783983084a7807387a1a471))).map Grid.toRows)
private def box27686_7_gram575_run0 : Option (Grid 12) := box27686_7_gram575_run0Rows.map Grid.ofRows
private theorem box27686_7_gram575_run0_eq : (box27686_7_gram574_left.bind (run row27686Orientation.signs 31 0x8174817387a1849098109174819397839173807387a1879140819871973190318490918098109174819397839180981091749783983084a7807387a1a471)) = box27686_7_gram575_run0 := by decide +kernel

private theorem box27686_7_gram575_run : box27686_7_gram574_left.bind (run row27686Orientation.signs 31 0x8174817387a1849098109174819397839173807387a1879140819871973190318490918098109174819397839180981091749783983084a7807387a1a471) = box27686_7_gram575_run0 :=
  box27686_7_gram575_run0_eq

def box27686_7_gram575 : Tree 12 := .close 31 0x8174817387a1849098109174819397839173807387a1879140819871973190318490918098109174819397839180981091749783983084a7807387a1a471
private theorem box27686_7_gram575_checked : box27686_7_gram575.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram574_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram575_run (by decide +kernel)

private def box27686_7_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram574_right.bind (run row27686Orientation.signs 12 0x98408493403198308473807387a1437143a787a3a471a371))).map Grid.toRows)
private def box27686_7_gram576_run0 : Option (Grid 12) := box27686_7_gram576_run0Rows.map Grid.ofRows
private theorem box27686_7_gram576_run0_eq : (box27686_7_gram574_right.bind (run row27686Orientation.signs 12 0x98408493403198308473807387a1437143a787a3a471a371)) = box27686_7_gram576_run0 := by decide +kernel

private theorem box27686_7_gram576_run : box27686_7_gram574_right.bind (run row27686Orientation.signs 12 0x98408493403198308473807387a1437143a787a3a471a371) = box27686_7_gram576_run0 :=
  box27686_7_gram576_run0_eq

private def box27686_7_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram576_run0 0 0 3 7 (72573870776630) false).map Grid.toRows)
private def box27686_7_gram576_left : Option (Grid 12) := box27686_7_gram576_leftRows.map Grid.ofRows
private theorem box27686_7_gram576_left_eq : splitChild? row27686Orientation.signs box27686_7_gram576_run0 0 0 3 7 (72573870776630) false = box27686_7_gram576_left := by decide +kernel

private def box27686_7_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram576_run0 0 0 3 7 (72573870776630) true).map Grid.toRows)
private def box27686_7_gram576_right : Option (Grid 12) := box27686_7_gram576_rightRows.map Grid.ofRows
private theorem box27686_7_gram576_right_eq : splitChild? row27686Orientation.signs box27686_7_gram576_run0 0 0 3 7 (72573870776630) true = box27686_7_gram576_right := by decide +kernel

private def box27686_7_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram576_left.bind (run row27686Orientation.signs 32 0x91a8a987a1877194a9748193917387a1a981a481a9719871a471874197318490981071949174819397839873807387a18091408184718741973190318193917384909810917497838473807387a190318193917398109174978398408473807343717031))).map Grid.toRows)
private def box27686_7_gram577_run0 : Option (Grid 12) := box27686_7_gram577_run0Rows.map Grid.ofRows
private theorem box27686_7_gram577_run0_eq : (box27686_7_gram576_left.bind (run row27686Orientation.signs 32 0x91a8a987a1877194a9748193917387a1a981a481a9719871a471874197318490981071949174819397839873807387a18091408184718741973190318193917384909810917497838473807387a190318193917398109174978398408473807343717031)) = box27686_7_gram577_run0 := by decide +kernel

private def box27686_7_gram577_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram577_run0.bind (run row27686Orientation.signs 18 0x91a8a987a1877194a9748193917387a1a981a481a9719871a47187419731849098107194))).map Grid.toRows)
private def box27686_7_gram577_run32 : Option (Grid 12) := box27686_7_gram577_run32Rows.map Grid.ofRows
private theorem box27686_7_gram577_run32_eq : (box27686_7_gram577_run0.bind (run row27686Orientation.signs 18 0x91a8a987a1877194a9748193917387a1a981a481a9719871a47187419731849098107194)) = box27686_7_gram577_run32 := by decide +kernel

private theorem box27686_7_gram577_run : box27686_7_gram576_left.bind (run row27686Orientation.signs 50 0x91a8a987a1877194a9748193917387a1a981a481a9719871a471874197318490981071949174819397839873807387a18091408184718741973190318193917384909810917497838473807387a190318193917398109174978398408473807343717031) = box27686_7_gram577_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x91a8a987a1877194a9748193917387a1a981a481a9719871a471874197318490981071949174819397839873807387a18091408184718741973190318193917384909810917497838473807387a190318193917398109174978398408473807343717031 box27686_7_gram577_run0_eq (box27686_7_gram577_run32_eq)

def box27686_7_gram577 : Tree 12 := .close 50 0x91a8a987a1877194a9748193917387a1a981a481a9719871a471874197318490981071949174819397839873807387a18091408184718741973190318193917384909810917497838473807387a190318193917398109174978398408473807343717031
private theorem box27686_7_gram577_checked : box27686_7_gram577.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram576_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram577_run (by decide +kernel)

private def box27686_7_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram576_right.bind (run row27686Orientation.signs 32 0xa8718741849071948193978391738173807387a1809140819871847187419731903170318490981071949174819397839173807387a19871973187319031917481939783917387a1981091748193978391739840917497838473807343717031))).map Grid.toRows)
private def box27686_7_gram578_run0 : Option (Grid 12) := box27686_7_gram578_run0Rows.map Grid.ofRows
private theorem box27686_7_gram578_run0_eq : (box27686_7_gram576_right.bind (run row27686Orientation.signs 32 0xa8718741849071948193978391738173807387a1809140819871847187419731903170318490981071949174819397839173807387a19871973187319031917481939783917387a1981091748193978391739840917497838473807343717031)) = box27686_7_gram578_run0 := by decide +kernel

private def box27686_7_gram578_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram578_run0.bind (run row27686Orientation.signs 16 0xa8718741849071948193978391738173807387a1809140819871847187419731))).map Grid.toRows)
private def box27686_7_gram578_run32 : Option (Grid 12) := box27686_7_gram578_run32Rows.map Grid.ofRows
private theorem box27686_7_gram578_run32_eq : (box27686_7_gram578_run0.bind (run row27686Orientation.signs 16 0xa8718741849071948193978391738173807387a1809140819871847187419731)) = box27686_7_gram578_run32 := by decide +kernel

private theorem box27686_7_gram578_run : box27686_7_gram576_right.bind (run row27686Orientation.signs 48 0xa8718741849071948193978391738173807387a1809140819871847187419731903170318490981071949174819397839173807387a19871973187319031917481939783917387a1981091748193978391739840917497838473807343717031) = box27686_7_gram578_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0xa8718741849071948193978391738173807387a1809140819871847187419731903170318490981071949174819397839173807387a19871973187319031917481939783917387a1981091748193978391739840917497838473807343717031 box27686_7_gram578_run0_eq (box27686_7_gram578_run32_eq)

def box27686_7_gram578 : Tree 12 := .close 48 0xa8718741849071948193978391738173807387a1809140819871847187419731903170318490981071949174819397839173807387a19871973187319031917481939783917387a1981091748193978391739840917497838473807343717031
private theorem box27686_7_gram578_checked : box27686_7_gram578.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram576_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram578_run (by decide +kernel)

def box27686_7_gram576 : Tree 12 := .split 12 0x98408493403198308473807387a1437143a787a3a471a371 3 7 (72573870776630) box27686_7_gram577 box27686_7_gram578
private theorem box27686_7_gram576_checked : box27686_7_gram576.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram574_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram576_run box27686_7_gram576_left_eq box27686_7_gram576_right_eq box27686_7_gram577_checked box27686_7_gram578_checked

def box27686_7_gram574 : Tree 12 := .split 1 0x7031 1 10 (87828585099816) box27686_7_gram575 box27686_7_gram576
theorem box27686_7_gram574_checked : box27686_7_gram574.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram573_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram574_run box27686_7_gram574_left_eq box27686_7_gram574_right_eq box27686_7_gram575_checked box27686_7_gram576_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
