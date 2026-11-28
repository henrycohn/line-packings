module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box08.Bounds

/-! # Gram checks for row 27658 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_8_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram136_right.bind (run row27658Orientation.signs 11 0x7154b08354718071b384715443505471507171545471))).map Grid.toRows)
private def box27658_8_gram170_run0 : Option (Grid 12) := box27658_8_gram170_run0Rows.map Grid.ofRows
private theorem box27658_8_gram170_run0_eq : (box27658_8_gram136_right.bind (run row27658Orientation.signs 11 0x7154b08354718071b384715443505471507171545471)) = box27658_8_gram170_run0 := by decide +kernel

private theorem box27658_8_gram170_run : box27658_8_gram136_right.bind (run row27658Orientation.signs 11 0x7154b08354718071b384715443505471507171545471) = box27658_8_gram170_run0 :=
  box27658_8_gram170_run0_eq

private def box27658_8_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram170_run0 0 0 0 7 (139138169658948) false).map Grid.toRows)
private def box27658_8_gram170_left : Option (Grid 12) := box27658_8_gram170_leftRows.map Grid.ofRows
private theorem box27658_8_gram170_left_eq : splitChild? row27658Orientation.signs box27658_8_gram170_run0 0 0 0 7 (139138169658948) false = box27658_8_gram170_left := by decide +kernel

private def box27658_8_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram170_run0 0 0 0 7 (139138169658948) true).map Grid.toRows)
private def box27658_8_gram170_right : Option (Grid 12) := box27658_8_gram170_rightRows.map Grid.ofRows
private theorem box27658_8_gram170_right_eq : splitChild? row27658Orientation.signs box27658_8_gram170_run0 0 0 0 7 (139138169658948) true = box27658_8_gram170_right := by decide +kernel

private def box27658_8_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram170_left.bind (run row27658Orientation.signs 32 0x954071549053847154718071507153414031435095407154905354715071534140314350954071545471437171545471507171545471715454717154547171545471))).map Grid.toRows)
private def box27658_8_gram171_run0 : Option (Grid 12) := box27658_8_gram171_run0Rows.map Grid.ofRows
private theorem box27658_8_gram171_run0_eq : (box27658_8_gram170_left.bind (run row27658Orientation.signs 32 0x954071549053847154718071507153414031435095407154905354715071534140314350954071545471437171545471507171545471715454717154547171545471)) = box27658_8_gram171_run0 := by decide +kernel

private def box27658_8_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram171_run0.bind (run row27658Orientation.signs 1 0x9540))).map Grid.toRows)
private def box27658_8_gram171_run32 : Option (Grid 12) := box27658_8_gram171_run32Rows.map Grid.ofRows
private theorem box27658_8_gram171_run32_eq : (box27658_8_gram171_run0.bind (run row27658Orientation.signs 1 0x9540)) = box27658_8_gram171_run32 := by decide +kernel

private theorem box27658_8_gram171_run : box27658_8_gram170_left.bind (run row27658Orientation.signs 33 0x954071549053847154718071507153414031435095407154905354715071534140314350954071545471437171545471507171545471715454717154547171545471) = box27658_8_gram171_run32 :=
  run_from_eq row27658Orientation.signs 32 1 0x954071549053847154718071507153414031435095407154905354715071534140314350954071545471437171545471507171545471715454717154547171545471 box27658_8_gram171_run0_eq (box27658_8_gram171_run32_eq)

private def box27658_8_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram171_run32 0 0 0 7 (126221789236449) false).map Grid.toRows)
private def box27658_8_gram171_left : Option (Grid 12) := box27658_8_gram171_leftRows.map Grid.ofRows
private theorem box27658_8_gram171_left_eq : splitChild? row27658Orientation.signs box27658_8_gram171_run32 0 0 0 7 (126221789236449) false = box27658_8_gram171_left := by decide +kernel

private def box27658_8_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram171_run32 0 0 0 7 (126221789236449) true).map Grid.toRows)
private def box27658_8_gram171_right : Option (Grid 12) := box27658_8_gram171_rightRows.map Grid.ofRows
private theorem box27658_8_gram171_right_eq : splitChild? row27658Orientation.signs box27658_8_gram171_run32 0 0 0 7 (126221789236449) true = box27658_8_gram171_right := by decide +kernel

private def box27658_8_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram171_left.bind (run row27658Orientation.signs 32 0x108381b2b182b1528271b5a6b296926581939253b6219840954065ba6197b296b1849174b19392539053b642653264715341762143509740b54095406197b296b695b384b28491746493925390536532613282715271427150715341b2909270217043509740b54095402130b084507461738073975342539053763253714371407132707310))).map Grid.toRows)
private def box27658_8_gram172_run0 : Option (Grid 12) := box27658_8_gram172_run0Rows.map Grid.ofRows
private theorem box27658_8_gram172_run0_eq : (box27658_8_gram171_left.bind (run row27658Orientation.signs 32 0x108381b2b182b1528271b5a6b296926581939253b6219840954065ba6197b296b1849174b19392539053b642653264715341762143509740b54095406197b296b695b384b28491746493925390536532613282715271427150715341b2909270217043509740b54095402130b084507461738073975342539053763253714371407132707310)) = box27658_8_gram172_run0 := by decide +kernel

private def box27658_8_gram172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram172_run0.bind (run row27658Orientation.signs 32 0x108381b2b182b1528271b5a6b296926581939253b6219840954065ba6197b296b1849174b19392539053b642653264715341762143509740b54095406197b296b695b384b284))).map Grid.toRows)
private def box27658_8_gram172_run32 : Option (Grid 12) := box27658_8_gram172_run32Rows.map Grid.ofRows
private theorem box27658_8_gram172_run32_eq : (box27658_8_gram172_run0.bind (run row27658Orientation.signs 32 0x108381b2b182b1528271b5a6b296926581939253b6219840954065ba6197b296b1849174b19392539053b642653264715341762143509740b54095406197b296b695b384b284)) = box27658_8_gram172_run32 := by decide +kernel

private def box27658_8_gram172_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram172_run32.bind (run row27658Orientation.signs 3 0x108381b2b182))).map Grid.toRows)
private def box27658_8_gram172_run64 : Option (Grid 12) := box27658_8_gram172_run64Rows.map Grid.ofRows
private theorem box27658_8_gram172_run64_eq : (box27658_8_gram172_run32.bind (run row27658Orientation.signs 3 0x108381b2b182)) = box27658_8_gram172_run64 := by decide +kernel

private theorem box27658_8_gram172_run : box27658_8_gram171_left.bind (run row27658Orientation.signs 67 0x108381b2b182b1528271b5a6b296926581939253b6219840954065ba6197b296b1849174b19392539053b642653264715341762143509740b54095406197b296b695b384b28491746493925390536532613282715271427150715341b2909270217043509740b54095402130b084507461738073975342539053763253714371407132707310) = box27658_8_gram172_run64 :=
  run_from_eq row27658Orientation.signs 32 35 0x108381b2b182b1528271b5a6b296926581939253b6219840954065ba6197b296b1849174b19392539053b642653264715341762143509740b54095406197b296b695b384b28491746493925390536532613282715271427150715341b2909270217043509740b54095402130b084507461738073975342539053763253714371407132707310 box27658_8_gram172_run0_eq (run_from_eq row27658Orientation.signs 32 3 0x108381b2b182b1528271b5a6b296926581939253b6219840954065ba6197b296b1849174b19392539053b642653264715341762143509740b54095406197b296b695b384b284 box27658_8_gram172_run32_eq (box27658_8_gram172_run64_eq))

def box27658_8_gram172 : Tree 12 := .close 67 0x108381b2b182b1528271b5a6b296926581939253b6219840954065ba6197b296b1849174b19392539053b642653264715341762143509740b54095406197b296b695b384b28491746493925390536532613282715271427150715341b2909270217043509740b54095402130b084507461738073975342539053763253714371407132707310
private theorem box27658_8_gram172_checked : box27658_8_gram172.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram171_left = true :=
  Tree.checkToFrom_close_eq box27658_8_gram172_run (by decide +kernel)

private def box27658_8_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram171_right.bind (run row27658Orientation.signs 25 0xb5909540b3849053b78143504250b7409540b184b084b193975391539053534140319540b384917443718071507197407310))).map Grid.toRows)
private def box27658_8_gram173_run0 : Option (Grid 12) := box27658_8_gram173_run0Rows.map Grid.ofRows
private theorem box27658_8_gram173_run0_eq : (box27658_8_gram171_right.bind (run row27658Orientation.signs 25 0xb5909540b3849053b78143504250b7409540b184b084b193975391539053534140319540b384917443718071507197407310)) = box27658_8_gram173_run0 := by decide +kernel

private theorem box27658_8_gram173_run : box27658_8_gram171_right.bind (run row27658Orientation.signs 25 0xb5909540b3849053b78143504250b7409540b184b084b193975391539053534140319540b384917443718071507197407310) = box27658_8_gram173_run0 :=
  box27658_8_gram173_run0_eq

private def box27658_8_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram173_run0 0 0 0 7 (132679979447698) false).map Grid.toRows)
private def box27658_8_gram173_left : Option (Grid 12) := box27658_8_gram173_leftRows.map Grid.ofRows
private theorem box27658_8_gram173_left_eq : splitChild? row27658Orientation.signs box27658_8_gram173_run0 0 0 0 7 (132679979447698) false = box27658_8_gram173_left := by decide +kernel

private def box27658_8_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram173_run0 0 0 0 7 (132679979447698) true).map Grid.toRows)
private def box27658_8_gram173_right : Option (Grid 12) := box27658_8_gram173_rightRows.map Grid.ofRows
private theorem box27658_8_gram173_right_eq : splitChild? row27658Orientation.signs box27658_8_gram173_run0 0 0 0 7 (132679979447698) true = box27658_8_gram173_right := by decide +kernel

private def box27658_8_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram173_left.bind (run row27658Orientation.signs 32 0x217021b8b296b176b6a5b6956175926552742174b593b1939253615365325341b590827042709540914065bab384b08491745074b67380739053763253714371827140713270217097407310))).map Grid.toRows)
private def box27658_8_gram174_run0 : Option (Grid 12) := box27658_8_gram174_run0Rows.map Grid.ofRows
private theorem box27658_8_gram174_run0_eq : (box27658_8_gram173_left.bind (run row27658Orientation.signs 32 0x217021b8b296b176b6a5b6956175926552742174b593b1939253615365325341b590827042709540914065bab384b08491745074b67380739053763253714371827140713270217097407310)) = box27658_8_gram174_run0 := by decide +kernel

private def box27658_8_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram174_run0.bind (run row27658Orientation.signs 6 0x217021b8b296b176b6a5b695))).map Grid.toRows)
private def box27658_8_gram174_run32 : Option (Grid 12) := box27658_8_gram174_run32Rows.map Grid.ofRows
private theorem box27658_8_gram174_run32_eq : (box27658_8_gram174_run0.bind (run row27658Orientation.signs 6 0x217021b8b296b176b6a5b695)) = box27658_8_gram174_run32 := by decide +kernel

private theorem box27658_8_gram174_run : box27658_8_gram173_left.bind (run row27658Orientation.signs 38 0x217021b8b296b176b6a5b6956175926552742174b593b1939253615365325341b590827042709540914065bab384b08491745074b67380739053763253714371827140713270217097407310) = box27658_8_gram174_run32 :=
  run_from_eq row27658Orientation.signs 32 6 0x217021b8b296b176b6a5b6956175926552742174b593b1939253615365325341b590827042709540914065bab384b08491745074b67380739053763253714371827140713270217097407310 box27658_8_gram174_run0_eq (box27658_8_gram174_run32_eq)

def box27658_8_gram174 : Tree 12 := .close 38 0x217021b8b296b176b6a5b6956175926552742174b593b1939253615365325341b590827042709540914065bab384b08491745074b67380739053763253714371827140713270217097407310
private theorem box27658_8_gram174_checked : box27658_8_gram174.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram173_left = true :=
  Tree.checkToFrom_close_eq box27658_8_gram174_run (by decide +kernel)

private def box27658_8_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram173_right.bind (run row27658Orientation.signs 32 0x21b6b296b176b6a5b6956175b284b593b19365325341b5909540914065bab3849174b6735273617390537632b28143718271507140714231b2909270827042703270217097407310))).map Grid.toRows)
private def box27658_8_gram175_run0 : Option (Grid 12) := box27658_8_gram175_run0Rows.map Grid.ofRows
private theorem box27658_8_gram175_run0_eq : (box27658_8_gram173_right.bind (run row27658Orientation.signs 32 0x21b6b296b176b6a5b6956175b284b593b19365325341b5909540914065bab3849174b6735273617390537632b28143718271507140714231b2909270827042703270217097407310)) = box27658_8_gram175_run0 := by decide +kernel

private def box27658_8_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram175_run0.bind (run row27658Orientation.signs 4 0x21b6b296b176b6a5))).map Grid.toRows)
private def box27658_8_gram175_run32 : Option (Grid 12) := box27658_8_gram175_run32Rows.map Grid.ofRows
private theorem box27658_8_gram175_run32_eq : (box27658_8_gram175_run0.bind (run row27658Orientation.signs 4 0x21b6b296b176b6a5)) = box27658_8_gram175_run32 := by decide +kernel

private theorem box27658_8_gram175_run : box27658_8_gram173_right.bind (run row27658Orientation.signs 36 0x21b6b296b176b6a5b6956175b284b593b19365325341b5909540914065bab3849174b6735273617390537632b28143718271507140714231b2909270827042703270217097407310) = box27658_8_gram175_run32 :=
  run_from_eq row27658Orientation.signs 32 4 0x21b6b296b176b6a5b6956175b284b593b19365325341b5909540914065bab3849174b6735273617390537632b28143718271507140714231b2909270827042703270217097407310 box27658_8_gram175_run0_eq (box27658_8_gram175_run32_eq)

def box27658_8_gram175 : Tree 12 := .close 36 0x21b6b296b176b6a5b6956175b284b593b19365325341b5909540914065bab3849174b6735273617390537632b28143718271507140714231b2909270827042703270217097407310
private theorem box27658_8_gram175_checked : box27658_8_gram175.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram173_right = true :=
  Tree.checkToFrom_close_eq box27658_8_gram175_run (by decide +kernel)

def box27658_8_gram173 : Tree 12 := .split 25 0xb5909540b3849053b78143504250b7409540b184b084b193975391539053534140319540b384917443718071507197407310 0 7 (132679979447698) box27658_8_gram174 box27658_8_gram175
private theorem box27658_8_gram173_checked : box27658_8_gram173.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram171_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram173_run box27658_8_gram173_left_eq box27658_8_gram173_right_eq box27658_8_gram174_checked box27658_8_gram175_checked

def box27658_8_gram171 : Tree 12 := .split 33 0x954071549053847154718071507153414031435095407154905354715071534140314350954071545471437171545471507171545471715454717154547171545471 0 7 (126221789236449) box27658_8_gram172 box27658_8_gram173
private theorem box27658_8_gram171_checked : box27658_8_gram171.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram170_left = true :=
  Tree.checkToFrom_split_eq box27658_8_gram171_run box27658_8_gram171_left_eq box27658_8_gram171_right_eq box27658_8_gram172_checked box27658_8_gram173_checked

private def box27658_8_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram170_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_8_gram176_run0 : Option (Grid 12) := box27658_8_gram176_run0Rows.map Grid.ofRows
private theorem box27658_8_gram176_run0_eq : (box27658_8_gram170_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_8_gram176_run0 := by decide +kernel

private theorem box27658_8_gram176_run : box27658_8_gram170_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_8_gram176_run0 :=
  box27658_8_gram176_run0_eq

def box27658_8_gram176 : Tree 12 := .close 1 0x7210
private theorem box27658_8_gram176_checked : box27658_8_gram176.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram170_right = true :=
  Tree.checkToFrom_close_eq box27658_8_gram176_run (by decide +kernel)

def box27658_8_gram170 : Tree 12 := .split 11 0x7154b08354718071b384715443505471507171545471 0 7 (139138169658948) box27658_8_gram171 box27658_8_gram176
theorem box27658_8_gram170_checked : box27658_8_gram170.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram136_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram170_run box27658_8_gram170_left_eq box27658_8_gram170_right_eq box27658_8_gram171_checked box27658_8_gram176_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
