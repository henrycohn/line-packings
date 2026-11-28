module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram885_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_18_gram886_run0 : Option (Grid 12) := box27686_18_gram886_run0Rows.map Grid.ofRows
private theorem box27686_18_gram886_run0_eq : (box27686_18_gram885_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_18_gram886_run0 := by decide +kernel

private theorem box27686_18_gram886_run : box27686_18_gram885_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_18_gram886_run0 :=
  box27686_18_gram886_run0_eq

private def box27686_18_gram886_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram886_run0 0 0 1 10 (92309950884086) false).map Grid.toRows)
private def box27686_18_gram886_left : Option (Grid 12) := box27686_18_gram886_leftRows.map Grid.ofRows
private theorem box27686_18_gram886_left_eq : splitChild? row27686Orientation.signs box27686_18_gram886_run0 0 0 1 10 (92309950884086) false = box27686_18_gram886_left := by decide +kernel

private def box27686_18_gram886_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram886_run0 0 0 1 10 (92309950884086) true).map Grid.toRows)
private def box27686_18_gram886_right : Option (Grid 12) := box27686_18_gram886_rightRows.map Grid.ofRows
private theorem box27686_18_gram886_right_eq : splitChild? row27686Orientation.signs box27686_18_gram886_run0 0 0 1 10 (92309950884086) true = box27686_18_gram886_right := by decide +kernel

private def box27686_18_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram886_left.bind (run row27686Orientation.signs 32 0x873171848174817387a18490819391738173807387a184a14081987197318731903184a084909174819397839173807387a1a08140819871973190318490981084a79174819397839173807387a1987197319174819397839173987197319174978391809830a073807387a1a471a371))).map Grid.toRows)
private def box27686_18_gram887_run0 : Option (Grid 12) := box27686_18_gram887_run0Rows.map Grid.ofRows
private theorem box27686_18_gram887_run0_eq : (box27686_18_gram886_left.bind (run row27686Orientation.signs 32 0x873171848174817387a18490819391738173807387a184a14081987197318731903184a084909174819397839173807387a1a08140819871973190318490981084a79174819397839173807387a1987197319174819397839173987197319174978391809830a073807387a1a471a371)) = box27686_18_gram887_run0 := by decide +kernel

private def box27686_18_gram887_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram887_run0.bind (run row27686Orientation.signs 24 0x873171848174817387a18490819391738173807387a184a14081987197318731903184a0849091748193978391738073))).map Grid.toRows)
private def box27686_18_gram887_run32 : Option (Grid 12) := box27686_18_gram887_run32Rows.map Grid.ofRows
private theorem box27686_18_gram887_run32_eq : (box27686_18_gram887_run0.bind (run row27686Orientation.signs 24 0x873171848174817387a18490819391738173807387a184a14081987197318731903184a0849091748193978391738073)) = box27686_18_gram887_run32 := by decide +kernel

private theorem box27686_18_gram887_run : box27686_18_gram886_left.bind (run row27686Orientation.signs 56 0x873171848174817387a18490819391738173807387a184a14081987197318731903184a084909174819397839173807387a1a08140819871973190318490981084a79174819397839173807387a1987197319174819397839173987197319174978391809830a073807387a1a471a371) = box27686_18_gram887_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x873171848174817387a18490819391738173807387a184a14081987197318731903184a084909174819397839173807387a1a08140819871973190318490981084a79174819397839173807387a1987197319174819397839173987197319174978391809830a073807387a1a471a371 box27686_18_gram887_run0_eq (box27686_18_gram887_run32_eq)

def box27686_18_gram887 : Tree 12 := .close 56 0x873171848174817387a18490819391738173807387a184a14081987197318731903184a084909174819397839173807387a1a08140819871973190318490981084a79174819397839173807387a1987197319174819397839173987197319174978391809830a073807387a1a471a371
private theorem box27686_18_gram887_checked : box27686_18_gram887.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram886_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram887_run (by decide +kernel)

private def box27686_18_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram886_right.bind (run row27686Orientation.signs 4 0x43a775a1a471a371))).map Grid.toRows)
private def box27686_18_gram888_run0 : Option (Grid 12) := box27686_18_gram888_run0Rows.map Grid.ofRows
private theorem box27686_18_gram888_run0_eq : (box27686_18_gram886_right.bind (run row27686Orientation.signs 4 0x43a775a1a471a371)) = box27686_18_gram888_run0 := by decide +kernel

private theorem box27686_18_gram888_run : box27686_18_gram886_right.bind (run row27686Orientation.signs 4 0x43a775a1a471a371) = box27686_18_gram888_run0 :=
  box27686_18_gram888_run0_eq

private def box27686_18_gram888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram888_run0 0 0 3 7 (76300079227523) false).map Grid.toRows)
private def box27686_18_gram888_left : Option (Grid 12) := box27686_18_gram888_leftRows.map Grid.ofRows
private theorem box27686_18_gram888_left_eq : splitChild? row27686Orientation.signs box27686_18_gram888_run0 0 0 3 7 (76300079227523) false = box27686_18_gram888_left := by decide +kernel

private def box27686_18_gram888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram888_run0 0 0 3 7 (76300079227523) true).map Grid.toRows)
private def box27686_18_gram888_right : Option (Grid 12) := box27686_18_gram888_rightRows.map Grid.ofRows
private theorem box27686_18_gram888_right_eq : splitChild? row27686Orientation.signs box27686_18_gram888_run0 0 0 3 7 (76300079227523) true = box27686_18_gram888_right := by decide +kernel

private def box27686_18_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram888_left.bind (run row27686Orientation.signs 10 0x849340319830807387a1437143a787a3a3717031))).map Grid.toRows)
private def box27686_18_gram889_run0 : Option (Grid 12) := box27686_18_gram889_run0Rows.map Grid.ofRows
private theorem box27686_18_gram889_run0_eq : (box27686_18_gram888_left.bind (run row27686Orientation.signs 10 0x849340319830807387a1437143a787a3a3717031)) = box27686_18_gram889_run0 := by decide +kernel

private theorem box27686_18_gram889_run : box27686_18_gram888_left.bind (run row27686Orientation.signs 10 0x849340319830807387a1437143a787a3a3717031) = box27686_18_gram889_run0 :=
  box27686_18_gram889_run0_eq

private def box27686_18_gram889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram889_run0 0 0 1 10 (103808708221115) false).map Grid.toRows)
private def box27686_18_gram889_left : Option (Grid 12) := box27686_18_gram889_leftRows.map Grid.ofRows
private theorem box27686_18_gram889_left_eq : splitChild? row27686Orientation.signs box27686_18_gram889_run0 0 0 1 10 (103808708221115) false = box27686_18_gram889_left := by decide +kernel

private def box27686_18_gram889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram889_run0 0 0 1 10 (103808708221115) true).map Grid.toRows)
private def box27686_18_gram889_right : Option (Grid 12) := box27686_18_gram889_rightRows.map Grid.ofRows
private theorem box27686_18_gram889_right_eq : splitChild? row27686Orientation.signs box27686_18_gram889_run0 0 0 1 10 (103808708221115) true = box27686_18_gram889_right := by decide +kernel

private def box27686_18_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram889_left.bind (run row27686Orientation.signs 32 0x87a187919731719491748193978398739173817387a197317194917481939783917387a19810917481939783807387a1987181939173973198109174978398408473807387a1))).map Grid.toRows)
private def box27686_18_gram890_run0 : Option (Grid 12) := box27686_18_gram890_run0Rows.map Grid.ofRows
private theorem box27686_18_gram890_run0_eq : (box27686_18_gram889_left.bind (run row27686Orientation.signs 32 0x87a187919731719491748193978398739173817387a197317194917481939783917387a19810917481939783807387a1987181939173973198109174978398408473807387a1)) = box27686_18_gram890_run0 := by decide +kernel

private def box27686_18_gram890_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram890_run0.bind (run row27686Orientation.signs 3 0x87a187919731))).map Grid.toRows)
private def box27686_18_gram890_run32 : Option (Grid 12) := box27686_18_gram890_run32Rows.map Grid.ofRows
private theorem box27686_18_gram890_run32_eq : (box27686_18_gram890_run0.bind (run row27686Orientation.signs 3 0x87a187919731)) = box27686_18_gram890_run32 := by decide +kernel

private theorem box27686_18_gram890_run : box27686_18_gram889_left.bind (run row27686Orientation.signs 35 0x87a187919731719491748193978398739173817387a197317194917481939783917387a19810917481939783807387a1987181939173973198109174978398408473807387a1) = box27686_18_gram890_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x87a187919731719491748193978398739173817387a197317194917481939783917387a19810917481939783807387a1987181939173973198109174978398408473807387a1 box27686_18_gram890_run0_eq (box27686_18_gram890_run32_eq)

def box27686_18_gram890 : Tree 12 := .close 35 0x87a187919731719491748193978398739173817387a197317194917481939783917387a19810917481939783807387a1987181939173973198109174978398408473807387a1
private theorem box27686_18_gram890_checked : box27686_18_gram890.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram889_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram890_run (by decide +kernel)

private def box27686_18_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram889_right.bind (run row27686Orientation.signs 11 0x984084a0a0518473a0738073507387a175a1a471a371))).map Grid.toRows)
private def box27686_18_gram891_run0 : Option (Grid 12) := box27686_18_gram891_run0Rows.map Grid.ofRows
private theorem box27686_18_gram891_run0_eq : (box27686_18_gram889_right.bind (run row27686Orientation.signs 11 0x984084a0a0518473a0738073507387a175a1a471a371)) = box27686_18_gram891_run0 := by decide +kernel

private theorem box27686_18_gram891_run : box27686_18_gram889_right.bind (run row27686Orientation.signs 11 0x984084a0a0518473a0738073507387a175a1a471a371) = box27686_18_gram891_run0 :=
  box27686_18_gram891_run0_eq

private def box27686_18_gram891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram891_run0 0 0 1 7 (-57813678873001) false).map Grid.toRows)
private def box27686_18_gram891_left : Option (Grid 12) := box27686_18_gram891_leftRows.map Grid.ofRows
private theorem box27686_18_gram891_left_eq : splitChild? row27686Orientation.signs box27686_18_gram891_run0 0 0 1 7 (-57813678873001) false = box27686_18_gram891_left := by decide +kernel

private def box27686_18_gram891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram891_run0 0 0 1 7 (-57813678873001) true).map Grid.toRows)
private def box27686_18_gram891_right : Option (Grid 12) := box27686_18_gram891_rightRows.map Grid.ofRows
private theorem box27686_18_gram891_right_eq : splitChild? row27686Orientation.signs box27686_18_gram891_run0 0 0 1 7 (-57813678873001) true = box27686_18_gram891_right := by decide +kernel

private def box27686_18_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram891_left.bind (run row27686Orientation.signs 31 0x9781987197318190918098107184917481749783807387a184a1705187419031503184938193917398438471981084a79174978387a175a1a47153714371))).map Grid.toRows)
private def box27686_18_gram892_run0 : Option (Grid 12) := box27686_18_gram892_run0Rows.map Grid.ofRows
private theorem box27686_18_gram892_run0_eq : (box27686_18_gram891_left.bind (run row27686Orientation.signs 31 0x9781987197318190918098107184917481749783807387a184a1705187419031503184938193917398438471981084a79174978387a175a1a47153714371)) = box27686_18_gram892_run0 := by decide +kernel

private theorem box27686_18_gram892_run : box27686_18_gram891_left.bind (run row27686Orientation.signs 31 0x9781987197318190918098107184917481749783807387a184a1705187419031503184938193917398438471981084a79174978387a175a1a47153714371) = box27686_18_gram892_run0 :=
  box27686_18_gram892_run0_eq

def box27686_18_gram892 : Tree 12 := .close 31 0x9781987197318190918098107184917481749783807387a184a1705187419031503184938193917398438471981084a79174978387a175a1a47153714371
private theorem box27686_18_gram892_checked : box27686_18_gram892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram891_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram892_run (by decide +kernel)

private def box27686_18_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram891_right.bind (run row27686Orientation.signs 32 0x52b6b273b781874184909840b398b198b5979783807387a1b7819031803184909840b1988193b18391738073957184718741973190319840b398b1849174b7939783527387a184a19840b3988193917391749783807387a184a198a3819398438471403184a03270a94087a384938193a983a07380739143a07287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_18_gram893_run0 : Option (Grid 12) := box27686_18_gram893_run0Rows.map Grid.ofRows
private theorem box27686_18_gram893_run0_eq : (box27686_18_gram891_right.bind (run row27686Orientation.signs 32 0x52b6b273b781874184909840b398b198b5979783807387a1b7819031803184909840b1988193b18391738073957184718741973190319840b398b1849174b7939783527387a184a19840b3988193917391749783807387a184a198a3819398438471403184a03270a94087a384938193a983a07380739143a07287a175a1a471a37143717031)) = box27686_18_gram893_run0 := by decide +kernel

private def box27686_18_gram893_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram893_run0.bind (run row27686Orientation.signs 32 0x52b6b273b781874184909840b398b198b5979783807387a1b7819031803184909840b1988193b18391738073957184718741973190319840b398b1849174b7939783527387a1))).map Grid.toRows)
private def box27686_18_gram893_run32 : Option (Grid 12) := box27686_18_gram893_run32Rows.map Grid.ofRows
private theorem box27686_18_gram893_run32_eq : (box27686_18_gram893_run0.bind (run row27686Orientation.signs 32 0x52b6b273b781874184909840b398b198b5979783807387a1b7819031803184909840b1988193b18391738073957184718741973190319840b398b1849174b7939783527387a1)) = box27686_18_gram893_run32 := by decide +kernel

private def box27686_18_gram893_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram893_run32.bind (run row27686Orientation.signs 3 0x52b6b273b781))).map Grid.toRows)
private def box27686_18_gram893_run64 : Option (Grid 12) := box27686_18_gram893_run64Rows.map Grid.ofRows
private theorem box27686_18_gram893_run64_eq : (box27686_18_gram893_run32.bind (run row27686Orientation.signs 3 0x52b6b273b781)) = box27686_18_gram893_run64 := by decide +kernel

private theorem box27686_18_gram893_run : box27686_18_gram891_right.bind (run row27686Orientation.signs 67 0x52b6b273b781874184909840b398b198b5979783807387a1b7819031803184909840b1988193b18391738073957184718741973190319840b398b1849174b7939783527387a184a19840b3988193917391749783807387a184a198a3819398438471403184a03270a94087a384938193a983a07380739143a07287a175a1a471a37143717031) = box27686_18_gram893_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x52b6b273b781874184909840b398b198b5979783807387a1b7819031803184909840b1988193b18391738073957184718741973190319840b398b1849174b7939783527387a184a19840b3988193917391749783807387a184a198a3819398438471403184a03270a94087a384938193a983a07380739143a07287a175a1a471a37143717031 box27686_18_gram893_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x52b6b273b781874184909840b398b198b5979783807387a1b7819031803184909840b1988193b18391738073957184718741973190319840b398b1849174b7939783527387a1 box27686_18_gram893_run32_eq (box27686_18_gram893_run64_eq))

def box27686_18_gram893 : Tree 12 := .close 67 0x52b6b273b781874184909840b398b198b5979783807387a1b7819031803184909840b1988193b18391738073957184718741973190319840b398b1849174b7939783527387a184a19840b3988193917391749783807387a184a198a3819398438471403184a03270a94087a384938193a983a07380739143a07287a175a1a471a37143717031
private theorem box27686_18_gram893_checked : box27686_18_gram893.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram891_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram893_run (by decide +kernel)

def box27686_18_gram891 : Tree 12 := .split 11 0x984084a0a0518473a0738073507387a175a1a471a371 1 7 (-57813678873001) box27686_18_gram892 box27686_18_gram893
private theorem box27686_18_gram891_checked : box27686_18_gram891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram889_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram891_run box27686_18_gram891_left_eq box27686_18_gram891_right_eq box27686_18_gram892_checked box27686_18_gram893_checked

def box27686_18_gram889 : Tree 12 := .split 10 0x849340319830807387a1437143a787a3a3717031 1 10 (103808708221115) box27686_18_gram890 box27686_18_gram891
private theorem box27686_18_gram889_checked : box27686_18_gram889.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram888_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram889_run box27686_18_gram889_left_eq box27686_18_gram889_right_eq box27686_18_gram890_checked box27686_18_gram891_checked

private def box27686_18_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram888_right.bind (run row27686Orientation.signs 9 0x849350734031923087a3a371437170313270))).map Grid.toRows)
private def box27686_18_gram894_run0 : Option (Grid 12) := box27686_18_gram894_run0Rows.map Grid.ofRows
private theorem box27686_18_gram894_run0_eq : (box27686_18_gram888_right.bind (run row27686Orientation.signs 9 0x849350734031923087a3a371437170313270)) = box27686_18_gram894_run0 := by decide +kernel

private theorem box27686_18_gram894_run : box27686_18_gram888_right.bind (run row27686Orientation.signs 9 0x849350734031923087a3a371437170313270) = box27686_18_gram894_run0 :=
  box27686_18_gram894_run0_eq

private def box27686_18_gram894_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram894_run0 0 0 1 10 (103808708221115) false).map Grid.toRows)
private def box27686_18_gram894_left : Option (Grid 12) := box27686_18_gram894_leftRows.map Grid.ofRows
private theorem box27686_18_gram894_left_eq : splitChild? row27686Orientation.signs box27686_18_gram894_run0 0 0 1 10 (103808708221115) false = box27686_18_gram894_left := by decide +kernel

private def box27686_18_gram894_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram894_run0 0 0 1 10 (103808708221115) true).map Grid.toRows)
private def box27686_18_gram894_right : Option (Grid 12) := box27686_18_gram894_rightRows.map Grid.ofRows
private theorem box27686_18_gram894_right_eq : splitChild? row27686Orientation.signs box27686_18_gram894_run0 0 0 1 10 (103808708221115) true = box27686_18_gram894_right := by decide +kernel

private def box27686_18_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram894_left.bind (run row27686Orientation.signs 32 0x719891749783817387a1987187419731849098107194917497838173807387a140818471873190318193917398409174978384a084909830a073807387a1a471a051))).map Grid.toRows)
private def box27686_18_gram895_run0 : Option (Grid 12) := box27686_18_gram895_run0Rows.map Grid.ofRows
private theorem box27686_18_gram895_run0_eq : (box27686_18_gram894_left.bind (run row27686Orientation.signs 32 0x719891749783817387a1987187419731849098107194917497838173807387a140818471873190318193917398409174978384a084909830a073807387a1a471a051)) = box27686_18_gram895_run0 := by decide +kernel

private def box27686_18_gram895_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram895_run0.bind (run row27686Orientation.signs 1 0x7198))).map Grid.toRows)
private def box27686_18_gram895_run32 : Option (Grid 12) := box27686_18_gram895_run32Rows.map Grid.ofRows
private theorem box27686_18_gram895_run32_eq : (box27686_18_gram895_run0.bind (run row27686Orientation.signs 1 0x7198)) = box27686_18_gram895_run32 := by decide +kernel

private theorem box27686_18_gram895_run : box27686_18_gram894_left.bind (run row27686Orientation.signs 33 0x719891749783817387a1987187419731849098107194917497838173807387a140818471873190318193917398409174978384a084909830a073807387a1a471a051) = box27686_18_gram895_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x719891749783817387a1987187419731849098107194917497838173807387a140818471873190318193917398409174978384a084909830a073807387a1a471a051 box27686_18_gram895_run0_eq (box27686_18_gram895_run32_eq)

def box27686_18_gram895 : Tree 12 := .close 33 0x719891749783817387a1987187419731849098107194917497838173807387a140818471873190318193917398409174978384a084909830a073807387a1a471a051
private theorem box27686_18_gram895_checked : box27686_18_gram895.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram894_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram895_run (by decide +kernel)

private def box27686_18_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram894_right.bind (run row27686Orientation.signs 32 0x52b6527375a1b28182718731b198b597b297b1977194819382739173217375a1b7819731873192a0a980327071947094b184a97491749783b183a273a073807387a1a381a08190318031849032709840b3987094819391734081957184719731903184909810b79491749783807387a18193917384a0984091749783807387a18193917391749783984084a08490983084a7a073807387a175a1a371a051))).map Grid.toRows)
private def box27686_18_gram896_run0 : Option (Grid 12) := box27686_18_gram896_run0Rows.map Grid.ofRows
private theorem box27686_18_gram896_run0_eq : (box27686_18_gram894_right.bind (run row27686Orientation.signs 32 0x52b6527375a1b28182718731b198b597b297b1977194819382739173217375a1b7819731873192a0a980327071947094b184a97491749783b183a273a073807387a1a381a08190318031849032709840b3987094819391734081957184719731903184909810b79491749783807387a18193917384a0984091749783807387a18193917391749783984084a08490983084a7a073807387a175a1a371a051)) = box27686_18_gram896_run0 := by decide +kernel

private def box27686_18_gram896_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram896_run0.bind (run row27686Orientation.signs 32 0x52b6527375a1b28182718731b198b597b297b1977194819382739173217375a1b7819731873192a0a980327071947094b184a97491749783b183a273a073807387a1a381a08190318031849032709840b398709481939173408195718471))).map Grid.toRows)
private def box27686_18_gram896_run32 : Option (Grid 12) := box27686_18_gram896_run32Rows.map Grid.ofRows
private theorem box27686_18_gram896_run32_eq : (box27686_18_gram896_run0.bind (run row27686Orientation.signs 32 0x52b6527375a1b28182718731b198b597b297b1977194819382739173217375a1b7819731873192a0a980327071947094b184a97491749783b183a273a073807387a1a381a08190318031849032709840b398709481939173408195718471)) = box27686_18_gram896_run32 := by decide +kernel

private def box27686_18_gram896_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram896_run32.bind (run row27686Orientation.signs 15 0x52b6527375a1b28182718731b198b597b297b19771948193827391732173))).map Grid.toRows)
private def box27686_18_gram896_run64 : Option (Grid 12) := box27686_18_gram896_run64Rows.map Grid.ofRows
private theorem box27686_18_gram896_run64_eq : (box27686_18_gram896_run32.bind (run row27686Orientation.signs 15 0x52b6527375a1b28182718731b198b597b297b19771948193827391732173)) = box27686_18_gram896_run64 := by decide +kernel

private theorem box27686_18_gram896_run : box27686_18_gram894_right.bind (run row27686Orientation.signs 79 0x52b6527375a1b28182718731b198b597b297b1977194819382739173217375a1b7819731873192a0a980327071947094b184a97491749783b183a273a073807387a1a381a08190318031849032709840b3987094819391734081957184719731903184909810b79491749783807387a18193917384a0984091749783807387a18193917391749783984084a08490983084a7a073807387a175a1a371a051) = box27686_18_gram896_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x52b6527375a1b28182718731b198b597b297b1977194819382739173217375a1b7819731873192a0a980327071947094b184a97491749783b183a273a073807387a1a381a08190318031849032709840b3987094819391734081957184719731903184909810b79491749783807387a18193917384a0984091749783807387a18193917391749783984084a08490983084a7a073807387a175a1a371a051 box27686_18_gram896_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x52b6527375a1b28182718731b198b597b297b1977194819382739173217375a1b7819731873192a0a980327071947094b184a97491749783b183a273a073807387a1a381a08190318031849032709840b398709481939173408195718471 box27686_18_gram896_run32_eq (box27686_18_gram896_run64_eq))

def box27686_18_gram896 : Tree 12 := .close 79 0x52b6527375a1b28182718731b198b597b297b1977194819382739173217375a1b7819731873192a0a980327071947094b184a97491749783b183a273a073807387a1a381a08190318031849032709840b3987094819391734081957184719731903184909810b79491749783807387a18193917384a0984091749783807387a18193917391749783984084a08490983084a7a073807387a175a1a371a051
private theorem box27686_18_gram896_checked : box27686_18_gram896.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram894_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram896_run (by decide +kernel)

def box27686_18_gram894 : Tree 12 := .split 9 0x849350734031923087a3a371437170313270 1 10 (103808708221115) box27686_18_gram895 box27686_18_gram896
private theorem box27686_18_gram894_checked : box27686_18_gram894.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram888_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram894_run box27686_18_gram894_left_eq box27686_18_gram894_right_eq box27686_18_gram895_checked box27686_18_gram896_checked

def box27686_18_gram888 : Tree 12 := .split 4 0x43a775a1a471a371 3 7 (76300079227523) box27686_18_gram889 box27686_18_gram894
private theorem box27686_18_gram888_checked : box27686_18_gram888.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram886_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram888_run box27686_18_gram888_left_eq box27686_18_gram888_right_eq box27686_18_gram889_checked box27686_18_gram894_checked

def box27686_18_gram886 : Tree 12 := .split 1 0x7031 1 10 (92309950884086) box27686_18_gram887 box27686_18_gram888
theorem box27686_18_gram886_checked : box27686_18_gram886.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram885_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram886_run box27686_18_gram886_left_eq box27686_18_gram886_right_eq box27686_18_gram887_checked box27686_18_gram888_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
