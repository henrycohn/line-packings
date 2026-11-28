module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.Bounds

/-! # Gram checks for row 18909 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_11_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram241_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
private def box18909_11_gram242_run0 : Option (Grid 12) := box18909_11_gram242_run0Rows.map Grid.ofRows
private theorem box18909_11_gram242_run0_eq : (box18909_11_gram241_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_11_gram242_run0 := by decide +kernel

private theorem box18909_11_gram242_run : box18909_11_gram241_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_11_gram242_run0 :=
  box18909_11_gram242_run0_eq

private def box18909_11_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram242_run0 0 0 5 9 (99410840429724) false).map Grid.toRows)
private def box18909_11_gram242_left : Option (Grid 12) := box18909_11_gram242_leftRows.map Grid.ofRows
private theorem box18909_11_gram242_left_eq : splitChild? row18909Orientation.signs box18909_11_gram242_run0 0 0 5 9 (99410840429724) false = box18909_11_gram242_left := by decide +kernel

private def box18909_11_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram242_run0 0 0 5 9 (99410840429724) true).map Grid.toRows)
private def box18909_11_gram242_right : Option (Grid 12) := box18909_11_gram242_rightRows.map Grid.ofRows
private theorem box18909_11_gram242_right_eq : splitChild? row18909Orientation.signs box18909_11_gram242_run0 0 0 5 9 (99410840429724) true = box18909_11_gram242_right := by decide +kernel

private theorem box18909_11_gram243_run : box18909_11_gram242_left.bind (run row18909Orientation.signs 0 0x0) = box18909_11_gram242_left :=
  run_from_zero row18909Orientation.signs 0 box18909_11_gram242_left

private def box18909_11_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram242_left 0 0 1 9 (110683998851500) false).map Grid.toRows)
private def box18909_11_gram243_left : Option (Grid 12) := box18909_11_gram243_leftRows.map Grid.ofRows
private theorem box18909_11_gram243_left_eq : splitChild? row18909Orientation.signs box18909_11_gram242_left 0 0 1 9 (110683998851500) false = box18909_11_gram243_left := by decide +kernel

private def box18909_11_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram242_left 0 0 1 9 (110683998851500) true).map Grid.toRows)
private def box18909_11_gram243_right : Option (Grid 12) := box18909_11_gram243_rightRows.map Grid.ofRows
private theorem box18909_11_gram243_right_eq : splitChild? row18909Orientation.signs box18909_11_gram242_left 0 0 1 9 (110683998851500) true = box18909_11_gram243_right := by decide +kernel

private def box18909_11_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram243_left.bind (run row18909Orientation.signs 16 0x6390213021536052905150319351435153413210659461942153549153914391))).map Grid.toRows)
private def box18909_11_gram244_run0 : Option (Grid 12) := box18909_11_gram244_run0Rows.map Grid.ofRows
private theorem box18909_11_gram244_run0_eq : (box18909_11_gram243_left.bind (run row18909Orientation.signs 16 0x6390213021536052905150319351435153413210659461942153549153914391)) = box18909_11_gram244_run0 := by decide +kernel

private theorem box18909_11_gram244_run : box18909_11_gram243_left.bind (run row18909Orientation.signs 16 0x6390213021536052905150319351435153413210659461942153549153914391) = box18909_11_gram244_run0 :=
  box18909_11_gram244_run0_eq

private def box18909_11_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram244_run0 0 0 3 9 (-92436635969519) false).map Grid.toRows)
private def box18909_11_gram244_left : Option (Grid 12) := box18909_11_gram244_leftRows.map Grid.ofRows
private theorem box18909_11_gram244_left_eq : splitChild? row18909Orientation.signs box18909_11_gram244_run0 0 0 3 9 (-92436635969519) false = box18909_11_gram244_left := by decide +kernel

private def box18909_11_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram244_run0 0 0 3 9 (-92436635969519) true).map Grid.toRows)
private def box18909_11_gram244_right : Option (Grid 12) := box18909_11_gram244_rightRows.map Grid.ofRows
private theorem box18909_11_gram244_right_eq : splitChild? row18909Orientation.signs box18909_11_gram244_run0 0 0 3 9 (-92436635969519) true = box18909_11_gram244_right := by decide +kernel

private def box18909_11_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram244_left.bind (run row18909Orientation.signs 14 0x50425031403142966453925342536532639153914391935195313210))).map Grid.toRows)
private def box18909_11_gram245_run0 : Option (Grid 12) := box18909_11_gram245_run0Rows.map Grid.ofRows
private theorem box18909_11_gram245_run0_eq : (box18909_11_gram244_left.bind (run row18909Orientation.signs 14 0x50425031403142966453925342536532639153914391935195313210)) = box18909_11_gram245_run0 := by decide +kernel

private theorem box18909_11_gram245_run : box18909_11_gram244_left.bind (run row18909Orientation.signs 14 0x50425031403142966453925342536532639153914391935195313210) = box18909_11_gram245_run0 :=
  box18909_11_gram245_run0_eq

def box18909_11_gram245 : Tree 12 := .close 14 0x50425031403142966453925342536532639153914391935195313210
private theorem box18909_11_gram245_checked : box18909_11_gram245.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram244_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram245_run (by decide +kernel)

private def box18909_11_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram244_right.bind (run row18909Orientation.signs 25 0x6532659163212130321021966395619561946453925361526532639163906194645360526532503163903210659353919031))).map Grid.toRows)
private def box18909_11_gram246_run0 : Option (Grid 12) := box18909_11_gram246_run0Rows.map Grid.ofRows
private theorem box18909_11_gram246_run0_eq : (box18909_11_gram244_right.bind (run row18909Orientation.signs 25 0x6532659163212130321021966395619561946453925361526532639163906194645360526532503163903210659353919031)) = box18909_11_gram246_run0 := by decide +kernel

private theorem box18909_11_gram246_run : box18909_11_gram244_right.bind (run row18909Orientation.signs 25 0x6532659163212130321021966395619561946453925361526532639163906194645360526532503163903210659353919031) = box18909_11_gram246_run0 :=
  box18909_11_gram246_run0_eq

def box18909_11_gram246 : Tree 12 := .close 25 0x6532659163212130321021966395619561946453925361526532639163906194645360526532503163903210659353919031
private theorem box18909_11_gram246_checked : box18909_11_gram246.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram244_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram246_run (by decide +kernel)

def box18909_11_gram244 : Tree 12 := .split 16 0x6390213021536052905150319351435153413210659461942153549153914391 3 9 (-92436635969519) box18909_11_gram245 box18909_11_gram246
private theorem box18909_11_gram244_checked : box18909_11_gram244.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram243_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram244_run box18909_11_gram244_left_eq box18909_11_gram244_right_eq box18909_11_gram245_checked box18909_11_gram246_checked

private def box18909_11_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram243_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_11_gram247_run0 : Option (Grid 12) := box18909_11_gram247_run0Rows.map Grid.ofRows
private theorem box18909_11_gram247_run0_eq : (box18909_11_gram243_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_11_gram247_run0 := by decide +kernel

private theorem box18909_11_gram247_run : box18909_11_gram243_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_11_gram247_run0 :=
  box18909_11_gram247_run0_eq

def box18909_11_gram247 : Tree 12 := .close 1 0x9531
private theorem box18909_11_gram247_checked : box18909_11_gram247.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram243_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram247_run (by decide +kernel)

def box18909_11_gram243 : Tree 12 := .split 0 0x0 1 9 (110683998851500) box18909_11_gram244 box18909_11_gram247
private theorem box18909_11_gram243_checked : box18909_11_gram243.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram242_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram243_run box18909_11_gram243_left_eq box18909_11_gram243_right_eq box18909_11_gram244_checked box18909_11_gram247_checked

private theorem box18909_11_gram248_run : box18909_11_gram242_right.bind (run row18909Orientation.signs 0 0x0) = box18909_11_gram242_right :=
  run_from_zero row18909Orientation.signs 0 box18909_11_gram242_right

private def box18909_11_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram242_right 0 0 1 9 (111461825215968) false).map Grid.toRows)
private def box18909_11_gram248_left : Option (Grid 12) := box18909_11_gram248_leftRows.map Grid.ofRows
private theorem box18909_11_gram248_left_eq : splitChild? row18909Orientation.signs box18909_11_gram242_right 0 0 1 9 (111461825215968) false = box18909_11_gram248_left := by decide +kernel

private def box18909_11_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram242_right 0 0 1 9 (111461825215968) true).map Grid.toRows)
private def box18909_11_gram248_right : Option (Grid 12) := box18909_11_gram248_rightRows.map Grid.ofRows
private theorem box18909_11_gram248_right_eq : splitChild? row18909Orientation.signs box18909_11_gram242_right 0 0 1 9 (111461825215968) true = box18909_11_gram248_right := by decide +kernel

private def box18909_11_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram248_left.bind (run row18909Orientation.signs 6 0x435175416594549143919051))).map Grid.toRows)
private def box18909_11_gram249_run0 : Option (Grid 12) := box18909_11_gram249_run0Rows.map Grid.ofRows
private theorem box18909_11_gram249_run0_eq : (box18909_11_gram248_left.bind (run row18909Orientation.signs 6 0x435175416594549143919051)) = box18909_11_gram249_run0 := by decide +kernel

private theorem box18909_11_gram249_run : box18909_11_gram248_left.bind (run row18909Orientation.signs 6 0x435175416594549143919051) = box18909_11_gram249_run0 :=
  box18909_11_gram249_run0_eq

private def box18909_11_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram249_run0 0 0 3 9 (-94017899261327) false).map Grid.toRows)
private def box18909_11_gram249_left : Option (Grid 12) := box18909_11_gram249_leftRows.map Grid.ofRows
private theorem box18909_11_gram249_left_eq : splitChild? row18909Orientation.signs box18909_11_gram249_run0 0 0 3 9 (-94017899261327) false = box18909_11_gram249_left := by decide +kernel

private def box18909_11_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram249_run0 0 0 3 9 (-94017899261327) true).map Grid.toRows)
private def box18909_11_gram249_right : Option (Grid 12) := box18909_11_gram249_rightRows.map Grid.ofRows
private theorem box18909_11_gram249_right_eq : splitChild? row18909Orientation.signs box18909_11_gram249_run0 0 0 3 9 (-94017899261327) true = box18909_11_gram249_right := by decide +kernel

private def box18909_11_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram249_left.bind (run row18909Orientation.signs 32 0x6194215361526532645160516390213032106194215361526532645160516390213032106194645160512130321061942153615265326451639021303210619421536451605121303210619421536152653264516390213032106194609321536532639164513210619464532153615265326390213032102153605250316395534154317230a397709343919031))).map Grid.toRows)
private def box18909_11_gram250_run0 : Option (Grid 12) := box18909_11_gram250_run0Rows.map Grid.ofRows
private theorem box18909_11_gram250_run0_eq : (box18909_11_gram249_left.bind (run row18909Orientation.signs 32 0x6194215361526532645160516390213032106194215361526532645160516390213032106194645160512130321061942153615265326451639021303210619421536451605121303210619421536152653264516390213032106194609321536532639164513210619464532153615265326390213032102153605250316395534154317230a397709343919031)) = box18909_11_gram250_run0 := by decide +kernel

private def box18909_11_gram250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram250_run0.bind (run row18909Orientation.signs 32 0x619421536152653264516051639021303210619421536152653264516051639021303210619464516051213032106194215361526532645163902130321061942153645160512130321061942153))).map Grid.toRows)
private def box18909_11_gram250_run32 : Option (Grid 12) := box18909_11_gram250_run32Rows.map Grid.ofRows
private theorem box18909_11_gram250_run32_eq : (box18909_11_gram250_run0.bind (run row18909Orientation.signs 32 0x619421536152653264516051639021303210619421536152653264516051639021303210619464516051213032106194215361526532645163902130321061942153645160512130321061942153)) = box18909_11_gram250_run32 := by decide +kernel

private def box18909_11_gram250_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram250_run32.bind (run row18909Orientation.signs 7 0x6194215361526532645160516390))).map Grid.toRows)
private def box18909_11_gram250_run64 : Option (Grid 12) := box18909_11_gram250_run64Rows.map Grid.ofRows
private theorem box18909_11_gram250_run64_eq : (box18909_11_gram250_run32.bind (run row18909Orientation.signs 7 0x6194215361526532645160516390)) = box18909_11_gram250_run64 := by decide +kernel

private theorem box18909_11_gram250_run : box18909_11_gram249_left.bind (run row18909Orientation.signs 71 0x6194215361526532645160516390213032106194215361526532645160516390213032106194645160512130321061942153615265326451639021303210619421536451605121303210619421536152653264516390213032106194609321536532639164513210619464532153615265326390213032102153605250316395534154317230a397709343919031) = box18909_11_gram250_run64 :=
  run_from_eq row18909Orientation.signs 32 39 0x6194215361526532645160516390213032106194215361526532645160516390213032106194645160512130321061942153615265326451639021303210619421536451605121303210619421536152653264516390213032106194609321536532639164513210619464532153615265326390213032102153605250316395534154317230a397709343919031 box18909_11_gram250_run0_eq (run_from_eq row18909Orientation.signs 32 7 0x619421536152653264516051639021303210619421536152653264516051639021303210619464516051213032106194215361526532645163902130321061942153645160512130321061942153 box18909_11_gram250_run32_eq (box18909_11_gram250_run64_eq))

private def box18909_11_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram250_run64 0 0 5 9 (115692189374333) false).map Grid.toRows)
private def box18909_11_gram250_left : Option (Grid 12) := box18909_11_gram250_leftRows.map Grid.ofRows
private theorem box18909_11_gram250_left_eq : splitChild? row18909Orientation.signs box18909_11_gram250_run64 0 0 5 9 (115692189374333) false = box18909_11_gram250_left := by decide +kernel

private def box18909_11_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram250_run64 0 0 5 9 (115692189374333) true).map Grid.toRows)
private def box18909_11_gram250_right : Option (Grid 12) := box18909_11_gram250_rightRows.map Grid.ofRows
private theorem box18909_11_gram250_right_eq : splitChild? row18909Orientation.signs box18909_11_gram250_run64 0 0 5 9 (115692189374333) true = box18909_11_gram250_right := by decide +kernel

private def box18909_11_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram250_left.bind (run row18909Orientation.signs 32 0x20a5a0939063a953905353625062a052605265326591a2716051321072a5a39563956195a975729321535062653275a1639192616051639021303210a1956195a9756194a29364539253215361526052653275a160515031639021303210a195a97561947593609321536532759154916391539164519051639021303210))).map Grid.toRows)
private def box18909_11_gram251_run0 : Option (Grid 12) := box18909_11_gram251_run0Rows.map Grid.ofRows
private theorem box18909_11_gram251_run0_eq : (box18909_11_gram250_left.bind (run row18909Orientation.signs 32 0x20a5a0939063a953905353625062a052605265326591a2716051321072a5a39563956195a975729321535062653275a1639192616051639021303210a1956195a9756194a29364539253215361526052653275a160515031639021303210a195a97561947593609321536532759154916391539164519051639021303210)) = box18909_11_gram251_run0 := by decide +kernel

private def box18909_11_gram251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram251_run0.bind (run row18909Orientation.signs 31 0x20a5a0939063a953905353625062a052605265326591a2716051321072a5a39563956195a975729321535062653275a1639192616051639021303210a195))).map Grid.toRows)
private def box18909_11_gram251_run32 : Option (Grid 12) := box18909_11_gram251_run32Rows.map Grid.ofRows
private theorem box18909_11_gram251_run32_eq : (box18909_11_gram251_run0.bind (run row18909Orientation.signs 31 0x20a5a0939063a953905353625062a052605265326591a2716051321072a5a39563956195a975729321535062653275a1639192616051639021303210a195)) = box18909_11_gram251_run32 := by decide +kernel

private theorem box18909_11_gram251_run : box18909_11_gram250_left.bind (run row18909Orientation.signs 63 0x20a5a0939063a953905353625062a052605265326591a2716051321072a5a39563956195a975729321535062653275a1639192616051639021303210a1956195a9756194a29364539253215361526052653275a160515031639021303210a195a97561947593609321536532759154916391539164519051639021303210) = box18909_11_gram251_run32 :=
  run_from_eq row18909Orientation.signs 32 31 0x20a5a0939063a953905353625062a052605265326591a2716051321072a5a39563956195a975729321535062653275a1639192616051639021303210a1956195a9756194a29364539253215361526052653275a160515031639021303210a195a97561947593609321536532759154916391539164519051639021303210 box18909_11_gram251_run0_eq (box18909_11_gram251_run32_eq)

def box18909_11_gram251 : Tree 12 := .close 63 0x20a5a0939063a953905353625062a052605265326591a2716051321072a5a39563956195a975729321535062653275a1639192616051639021303210a1956195a9756194a29364539253215361526052653275a160515031639021303210a195a97561947593609321536532759154916391539164519051639021303210
private theorem box18909_11_gram251_checked : box18909_11_gram251.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram250_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram251_run (by decide +kernel)

private def box18909_11_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram250_right.bind (run row18909Orientation.signs 32 0x65306310506260526391605150315397619464536152653275a16390a195a95360525031a3105397a195a975a05275a16391a271a231a031a195a9757293925375a1a097a195a9757593))).map Grid.toRows)
private def box18909_11_gram252_run0 : Option (Grid 12) := box18909_11_gram252_run0Rows.map Grid.ofRows
private theorem box18909_11_gram252_run0_eq : (box18909_11_gram250_right.bind (run row18909Orientation.signs 32 0x65306310506260526391605150315397619464536152653275a16390a195a95360525031a3105397a195a975a05275a16391a271a231a031a195a9757293925375a1a097a195a9757593)) = box18909_11_gram252_run0 := by decide +kernel

private def box18909_11_gram252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram252_run0.bind (run row18909Orientation.signs 5 0x65306310506260526391))).map Grid.toRows)
private def box18909_11_gram252_run32 : Option (Grid 12) := box18909_11_gram252_run32Rows.map Grid.ofRows
private theorem box18909_11_gram252_run32_eq : (box18909_11_gram252_run0.bind (run row18909Orientation.signs 5 0x65306310506260526391)) = box18909_11_gram252_run32 := by decide +kernel

private theorem box18909_11_gram252_run : box18909_11_gram250_right.bind (run row18909Orientation.signs 37 0x65306310506260526391605150315397619464536152653275a16390a195a95360525031a3105397a195a975a05275a16391a271a231a031a195a9757293925375a1a097a195a9757593) = box18909_11_gram252_run32 :=
  run_from_eq row18909Orientation.signs 32 5 0x65306310506260526391605150315397619464536152653275a16390a195a95360525031a3105397a195a975a05275a16391a271a231a031a195a9757293925375a1a097a195a9757593 box18909_11_gram252_run0_eq (box18909_11_gram252_run32_eq)

def box18909_11_gram252 : Tree 12 := .close 37 0x65306310506260526391605150315397619464536152653275a16390a195a95360525031a3105397a195a975a05275a16391a271a231a031a195a9757293925375a1a097a195a9757593
private theorem box18909_11_gram252_checked : box18909_11_gram252.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram250_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram252_run (by decide +kernel)

def box18909_11_gram250 : Tree 12 := .split 71 0x6194215361526532645160516390213032106194215361526532645160516390213032106194645160512130321061942153615265326451639021303210619421536451605121303210619421536152653264516390213032106194609321536532639164513210619464532153615265326390213032102153605250316395534154317230a397709343919031 5 9 (115692189374333) box18909_11_gram251 box18909_11_gram252
private theorem box18909_11_gram250_checked : box18909_11_gram250.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram249_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram250_run box18909_11_gram250_left_eq box18909_11_gram250_right_eq box18909_11_gram251_checked box18909_11_gram252_checked

private theorem box18909_11_gram253_run : box18909_11_gram249_right.bind (run row18909Orientation.signs 0 0x0) = box18909_11_gram249_right :=
  run_from_zero row18909Orientation.signs 0 box18909_11_gram249_right

private def box18909_11_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram249_right 0 0 5 9 (115692189374333) false).map Grid.toRows)
private def box18909_11_gram253_left : Option (Grid 12) := box18909_11_gram253_leftRows.map Grid.ofRows
private theorem box18909_11_gram253_left_eq : splitChild? row18909Orientation.signs box18909_11_gram249_right 0 0 5 9 (115692189374333) false = box18909_11_gram253_left := by decide +kernel

private def box18909_11_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram249_right 0 0 5 9 (115692189374333) true).map Grid.toRows)
private def box18909_11_gram253_right : Option (Grid 12) := box18909_11_gram253_rightRows.map Grid.ofRows
private theorem box18909_11_gram253_right_eq : splitChild? row18909Orientation.signs box18909_11_gram249_right 0 0 5 9 (115692189374333) true = box18909_11_gram253_right := by decide +kernel

private def box18909_11_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram253_left.bind (run row18909Orientation.signs 8 0x63902153605250315341639554919051))).map Grid.toRows)
private def box18909_11_gram254_run0 : Option (Grid 12) := box18909_11_gram254_run0Rows.map Grid.ofRows
private theorem box18909_11_gram254_run0_eq : (box18909_11_gram253_left.bind (run row18909Orientation.signs 8 0x63902153605250315341639554919051)) = box18909_11_gram254_run0 := by decide +kernel

private theorem box18909_11_gram254_run : box18909_11_gram253_left.bind (run row18909Orientation.signs 8 0x63902153605250315341639554919051) = box18909_11_gram254_run0 :=
  box18909_11_gram254_run0_eq

private def box18909_11_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram254_run0 0 0 1 9 (97996411221940) false).map Grid.toRows)
private def box18909_11_gram254_left : Option (Grid 12) := box18909_11_gram254_leftRows.map Grid.ofRows
private theorem box18909_11_gram254_left_eq : splitChild? row18909Orientation.signs box18909_11_gram254_run0 0 0 1 9 (97996411221940) false = box18909_11_gram254_left := by decide +kernel

private def box18909_11_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram254_run0 0 0 1 9 (97996411221940) true).map Grid.toRows)
private def box18909_11_gram254_right : Option (Grid 12) := box18909_11_gram254_rightRows.map Grid.ofRows
private theorem box18909_11_gram254_right_eq : splitChild? row18909Orientation.signs box18909_11_gram254_run0 0 0 1 9 (97996411221940) true = box18909_11_gram254_right := by decide +kernel

private def box18909_11_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram254_left.bind (run row18909Orientation.signs 32 0x6052659160316321213032102196639561956194653263919261645150313210639561946453925321536152653263915341639021303210619464532153653254914391905190313210))).map Grid.toRows)
private def box18909_11_gram255_run0 : Option (Grid 12) := box18909_11_gram255_run0Rows.map Grid.ofRows
private theorem box18909_11_gram255_run0_eq : (box18909_11_gram254_left.bind (run row18909Orientation.signs 32 0x6052659160316321213032102196639561956194653263919261645150313210639561946453925321536152653263915341639021303210619464532153653254914391905190313210)) = box18909_11_gram255_run0 := by decide +kernel

private def box18909_11_gram255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram255_run0.bind (run row18909Orientation.signs 5 0x60526591603163212130))).map Grid.toRows)
private def box18909_11_gram255_run32 : Option (Grid 12) := box18909_11_gram255_run32Rows.map Grid.ofRows
private theorem box18909_11_gram255_run32_eq : (box18909_11_gram255_run0.bind (run row18909Orientation.signs 5 0x60526591603163212130)) = box18909_11_gram255_run32 := by decide +kernel

private theorem box18909_11_gram255_run : box18909_11_gram254_left.bind (run row18909Orientation.signs 37 0x6052659160316321213032102196639561956194653263919261645150313210639561946453925321536152653263915341639021303210619464532153653254914391905190313210) = box18909_11_gram255_run32 :=
  run_from_eq row18909Orientation.signs 32 5 0x6052659160316321213032102196639561956194653263919261645150313210639561946453925321536152653263915341639021303210619464532153653254914391905190313210 box18909_11_gram255_run0_eq (box18909_11_gram255_run32_eq)

def box18909_11_gram255 : Tree 12 := .close 37 0x6052659160316321213032102196639561956194653263919261645150313210639561946453925321536152653263915341639021303210619464532153653254914391905190313210
private theorem box18909_11_gram255_checked : box18909_11_gram255.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram254_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram255_run (by decide +kernel)

private def box18909_11_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram254_right.bind (run row18909Orientation.signs 25 0x6052653265916391603150316321639061946453615260526532639153415031639061946453653254915391439190519031))).map Grid.toRows)
private def box18909_11_gram256_run0 : Option (Grid 12) := box18909_11_gram256_run0Rows.map Grid.ofRows
private theorem box18909_11_gram256_run0_eq : (box18909_11_gram254_right.bind (run row18909Orientation.signs 25 0x6052653265916391603150316321639061946453615260526532639153415031639061946453653254915391439190519031)) = box18909_11_gram256_run0 := by decide +kernel

private theorem box18909_11_gram256_run : box18909_11_gram254_right.bind (run row18909Orientation.signs 25 0x6052653265916391603150316321639061946453615260526532639153415031639061946453653254915391439190519031) = box18909_11_gram256_run0 :=
  box18909_11_gram256_run0_eq

def box18909_11_gram256 : Tree 12 := .close 25 0x6052653265916391603150316321639061946453615260526532639153415031639061946453653254915391439190519031
private theorem box18909_11_gram256_checked : box18909_11_gram256.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram254_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram256_run (by decide +kernel)

def box18909_11_gram254 : Tree 12 := .split 8 0x63902153605250315341639554919051 1 9 (97996411221940) box18909_11_gram255 box18909_11_gram256
private theorem box18909_11_gram254_checked : box18909_11_gram254.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram253_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram254_run box18909_11_gram254_left_eq box18909_11_gram254_right_eq box18909_11_gram255_checked box18909_11_gram256_checked

private def box18909_11_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram253_right.bind (run row18909Orientation.signs 1 0x6395))).map Grid.toRows)
private def box18909_11_gram257_run0 : Option (Grid 12) := box18909_11_gram257_run0Rows.map Grid.ofRows
private theorem box18909_11_gram257_run0_eq : (box18909_11_gram253_right.bind (run row18909Orientation.signs 1 0x6395)) = box18909_11_gram257_run0 := by decide +kernel

private theorem box18909_11_gram257_run : box18909_11_gram253_right.bind (run row18909Orientation.signs 1 0x6395) = box18909_11_gram257_run0 :=
  box18909_11_gram257_run0_eq

private def box18909_11_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram257_run0 0 0 1 9 (97996411221940) false).map Grid.toRows)
private def box18909_11_gram257_left : Option (Grid 12) := box18909_11_gram257_leftRows.map Grid.ofRows
private theorem box18909_11_gram257_left_eq : splitChild? row18909Orientation.signs box18909_11_gram257_run0 0 0 1 9 (97996411221940) false = box18909_11_gram257_left := by decide +kernel

private def box18909_11_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram257_run0 0 0 1 9 (97996411221940) true).map Grid.toRows)
private def box18909_11_gram257_right : Option (Grid 12) := box18909_11_gram257_rightRows.map Grid.ofRows
private theorem box18909_11_gram257_right_eq : splitChild? row18909Orientation.signs box18909_11_gram257_run0 0 0 1 9 (97996411221940) true = box18909_11_gram257_right := by decide +kernel

private def box18909_11_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram257_left.bind (run row18909Orientation.signs 32 0xa1956152a97192612130a195215361526532a6916390329092616051619461526532a9716451639021303210a1956194609392532153605265326391a9716451a251503121303210a19561946453215361526532a971a45153416390a1955491439190519031))).map Grid.toRows)
private def box18909_11_gram258_run0 : Option (Grid 12) := box18909_11_gram258_run0Rows.map Grid.ofRows
private theorem box18909_11_gram258_run0_eq : (box18909_11_gram257_left.bind (run row18909Orientation.signs 32 0xa1956152a97192612130a195215361526532a6916390329092616051619461526532a9716451639021303210a1956194609392532153605265326391a9716451a251503121303210a19561946453215361526532a971a45153416390a1955491439190519031)) = box18909_11_gram258_run0 := by decide +kernel

private def box18909_11_gram258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram258_run0.bind (run row18909Orientation.signs 19 0xa1956152a97192612130a195215361526532a6916390329092616051619461526532a9716451))).map Grid.toRows)
private def box18909_11_gram258_run32 : Option (Grid 12) := box18909_11_gram258_run32Rows.map Grid.ofRows
private theorem box18909_11_gram258_run32_eq : (box18909_11_gram258_run0.bind (run row18909Orientation.signs 19 0xa1956152a97192612130a195215361526532a6916390329092616051619461526532a9716451)) = box18909_11_gram258_run32 := by decide +kernel

private theorem box18909_11_gram258_run : box18909_11_gram257_left.bind (run row18909Orientation.signs 51 0xa1956152a97192612130a195215361526532a6916390329092616051619461526532a9716451639021303210a1956194609392532153605265326391a9716451a251503121303210a19561946453215361526532a971a45153416390a1955491439190519031) = box18909_11_gram258_run32 :=
  run_from_eq row18909Orientation.signs 32 19 0xa1956152a97192612130a195215361526532a6916390329092616051619461526532a9716451639021303210a1956194609392532153605265326391a9716451a251503121303210a19561946453215361526532a971a45153416390a1955491439190519031 box18909_11_gram258_run0_eq (box18909_11_gram258_run32_eq)

private def box18909_11_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram258_run32 0 0 3 9 (-82597577785289) false).map Grid.toRows)
private def box18909_11_gram258_left : Option (Grid 12) := box18909_11_gram258_leftRows.map Grid.ofRows
private theorem box18909_11_gram258_left_eq : splitChild? row18909Orientation.signs box18909_11_gram258_run32 0 0 3 9 (-82597577785289) false = box18909_11_gram258_left := by decide +kernel

private def box18909_11_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram258_run32 0 0 3 9 (-82597577785289) true).map Grid.toRows)
private def box18909_11_gram258_right : Option (Grid 12) := box18909_11_gram258_rightRows.map Grid.ofRows
private theorem box18909_11_gram258_right_eq : splitChild? row18909Orientation.signs box18909_11_gram258_run32 0 0 3 9 (-82597577785289) true = box18909_11_gram258_right := by decide +kernel

private def box18909_11_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram258_left.bind (run row18909Orientation.signs 32 0x6052653260a1a0616051a0315031a62163906170a2402130a610a3975397429692a5a1954253a052605275a1a6917691a491a971a071a9516051503132905397a097a195a97575937193709375a1a2619031))).map Grid.toRows)
private def box18909_11_gram259_run0 : Option (Grid 12) := box18909_11_gram259_run0Rows.map Grid.ofRows
private theorem box18909_11_gram259_run0_eq : (box18909_11_gram258_left.bind (run row18909Orientation.signs 32 0x6052653260a1a0616051a0315031a62163906170a2402130a610a3975397429692a5a1954253a052605275a1a6917691a491a971a071a9516051503132905397a097a195a97575937193709375a1a2619031)) = box18909_11_gram259_run0 := by decide +kernel

private def box18909_11_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram259_run0.bind (run row18909Orientation.signs 9 0x6052653260a1a0616051a0315031a6216390))).map Grid.toRows)
private def box18909_11_gram259_run32 : Option (Grid 12) := box18909_11_gram259_run32Rows.map Grid.ofRows
private theorem box18909_11_gram259_run32_eq : (box18909_11_gram259_run0.bind (run row18909Orientation.signs 9 0x6052653260a1a0616051a0315031a6216390)) = box18909_11_gram259_run32 := by decide +kernel

private theorem box18909_11_gram259_run : box18909_11_gram258_left.bind (run row18909Orientation.signs 41 0x6052653260a1a0616051a0315031a62163906170a2402130a610a3975397429692a5a1954253a052605275a1a6917691a491a971a071a9516051503132905397a097a195a97575937193709375a1a2619031) = box18909_11_gram259_run32 :=
  run_from_eq row18909Orientation.signs 32 9 0x6052653260a1a0616051a0315031a62163906170a2402130a610a3975397429692a5a1954253a052605275a1a6917691a491a971a071a9516051503132905397a097a195a97575937193709375a1a2619031 box18909_11_gram259_run0_eq (box18909_11_gram259_run32_eq)

def box18909_11_gram259 : Tree 12 := .close 41 0x6052653260a1a0616051a0315031a62163906170a2402130a610a3975397429692a5a1954253a052605275a1a6917691a491a971a071a9516051503132905397a097a195a97575937193709375a1a2619031
private theorem box18909_11_gram259_checked : box18909_11_gram259.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram258_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram259_run (by decide +kernel)

private def box18909_11_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram258_right.bind (run row18909Orientation.signs 32 0xa0b8b0a8a8b6b0a686736392b0626052a04260a1a6917691a491a291a971a071a96192614231a62163215021a8408740213032104296219692a5a19592636152a0526532a49174916391a291a971a471a0719261a9514031632132902130a195a975b2658793759371937093925321536152a052653275a163914391a261926190313290))).map Grid.toRows)
private def box18909_11_gram260_run0 : Option (Grid 12) := box18909_11_gram260_run0Rows.map Grid.ofRows
private theorem box18909_11_gram260_run0_eq : (box18909_11_gram258_right.bind (run row18909Orientation.signs 32 0xa0b8b0a8a8b6b0a686736392b0626052a04260a1a6917691a491a291a971a071a96192614231a62163215021a8408740213032104296219692a5a19592636152a0526532a49174916391a291a971a471a0719261a9514031632132902130a195a975b2658793759371937093925321536152a052653275a163914391a261926190313290)) = box18909_11_gram260_run0 := by decide +kernel

private def box18909_11_gram260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram260_run0.bind (run row18909Orientation.signs 32 0xa0b8b0a8a8b6b0a686736392b0626052a04260a1a6917691a491a291a971a071a96192614231a62163215021a8408740213032104296219692a5a19592636152a0526532))).map Grid.toRows)
private def box18909_11_gram260_run32 : Option (Grid 12) := box18909_11_gram260_run32Rows.map Grid.ofRows
private theorem box18909_11_gram260_run32_eq : (box18909_11_gram260_run0.bind (run row18909Orientation.signs 32 0xa0b8b0a8a8b6b0a686736392b0626052a04260a1a6917691a491a291a971a071a96192614231a62163215021a8408740213032104296219692a5a19592636152a0526532)) = box18909_11_gram260_run32 := by decide +kernel

private def box18909_11_gram260_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram260_run32.bind (run row18909Orientation.signs 2 0xa0b8b0a8))).map Grid.toRows)
private def box18909_11_gram260_run64 : Option (Grid 12) := box18909_11_gram260_run64Rows.map Grid.ofRows
private theorem box18909_11_gram260_run64_eq : (box18909_11_gram260_run32.bind (run row18909Orientation.signs 2 0xa0b8b0a8)) = box18909_11_gram260_run64 := by decide +kernel

private theorem box18909_11_gram260_run : box18909_11_gram258_right.bind (run row18909Orientation.signs 66 0xa0b8b0a8a8b6b0a686736392b0626052a04260a1a6917691a491a291a971a071a96192614231a62163215021a8408740213032104296219692a5a19592636152a0526532a49174916391a291a971a471a0719261a9514031632132902130a195a975b2658793759371937093925321536152a052653275a163914391a261926190313290) = box18909_11_gram260_run64 :=
  run_from_eq row18909Orientation.signs 32 34 0xa0b8b0a8a8b6b0a686736392b0626052a04260a1a6917691a491a291a971a071a96192614231a62163215021a8408740213032104296219692a5a19592636152a0526532a49174916391a291a971a471a0719261a9514031632132902130a195a975b2658793759371937093925321536152a052653275a163914391a261926190313290 box18909_11_gram260_run0_eq (run_from_eq row18909Orientation.signs 32 2 0xa0b8b0a8a8b6b0a686736392b0626052a04260a1a6917691a491a291a971a071a96192614231a62163215021a8408740213032104296219692a5a19592636152a0526532 box18909_11_gram260_run32_eq (box18909_11_gram260_run64_eq))

def box18909_11_gram260 : Tree 12 := .close 66 0xa0b8b0a8a8b6b0a686736392b0626052a04260a1a6917691a491a291a971a071a96192614231a62163215021a8408740213032104296219692a5a19592636152a0526532a49174916391a291a971a471a0719261a9514031632132902130a195a975b2658793759371937093925321536152a052653275a163914391a261926190313290
private theorem box18909_11_gram260_checked : box18909_11_gram260.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram258_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram260_run (by decide +kernel)

def box18909_11_gram258 : Tree 12 := .split 51 0xa1956152a97192612130a195215361526532a6916390329092616051619461526532a9716451639021303210a1956194609392532153605265326391a9716451a251503121303210a19561946453215361526532a971a45153416390a1955491439190519031 3 9 (-82597577785289) box18909_11_gram259 box18909_11_gram260
private theorem box18909_11_gram258_checked : box18909_11_gram258.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram257_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram258_run box18909_11_gram258_left_eq box18909_11_gram258_right_eq box18909_11_gram259_checked box18909_11_gram260_checked

private def box18909_11_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram257_right.bind (run row18909Orientation.signs 32 0x9165653232906350531092635062605150626532639160516390619464536152605265326391503163906194645360526532435153415031639054915391439190519031))).map Grid.toRows)
private def box18909_11_gram261_run0 : Option (Grid 12) := box18909_11_gram261_run0Rows.map Grid.ofRows
private theorem box18909_11_gram261_run0_eq : (box18909_11_gram257_right.bind (run row18909Orientation.signs 32 0x9165653232906350531092635062605150626532639160516390619464536152605265326391503163906194645360526532435153415031639054915391439190519031)) = box18909_11_gram261_run0 := by decide +kernel

private def box18909_11_gram261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram261_run0.bind (run row18909Orientation.signs 2 0x91656532))).map Grid.toRows)
private def box18909_11_gram261_run32 : Option (Grid 12) := box18909_11_gram261_run32Rows.map Grid.ofRows
private theorem box18909_11_gram261_run32_eq : (box18909_11_gram261_run0.bind (run row18909Orientation.signs 2 0x91656532)) = box18909_11_gram261_run32 := by decide +kernel

private theorem box18909_11_gram261_run : box18909_11_gram257_right.bind (run row18909Orientation.signs 34 0x9165653232906350531092635062605150626532639160516390619464536152605265326391503163906194645360526532435153415031639054915391439190519031) = box18909_11_gram261_run32 :=
  run_from_eq row18909Orientation.signs 32 2 0x9165653232906350531092635062605150626532639160516390619464536152605265326391503163906194645360526532435153415031639054915391439190519031 box18909_11_gram261_run0_eq (box18909_11_gram261_run32_eq)

def box18909_11_gram261 : Tree 12 := .close 34 0x9165653232906350531092635062605150626532639160516390619464536152605265326391503163906194645360526532435153415031639054915391439190519031
private theorem box18909_11_gram261_checked : box18909_11_gram261.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram257_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram261_run (by decide +kernel)

def box18909_11_gram257 : Tree 12 := .split 1 0x6395 1 9 (97996411221940) box18909_11_gram258 box18909_11_gram261
private theorem box18909_11_gram257_checked : box18909_11_gram257.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram253_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram257_run box18909_11_gram257_left_eq box18909_11_gram257_right_eq box18909_11_gram258_checked box18909_11_gram261_checked

def box18909_11_gram253 : Tree 12 := .split 0 0x0 5 9 (115692189374333) box18909_11_gram254 box18909_11_gram257
private theorem box18909_11_gram253_checked : box18909_11_gram253.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram249_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram253_run box18909_11_gram253_left_eq box18909_11_gram253_right_eq box18909_11_gram254_checked box18909_11_gram257_checked

def box18909_11_gram249 : Tree 12 := .split 6 0x435175416594549143919051 3 9 (-94017899261327) box18909_11_gram250 box18909_11_gram253
private theorem box18909_11_gram249_checked : box18909_11_gram249.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram248_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram249_run box18909_11_gram249_left_eq box18909_11_gram249_right_eq box18909_11_gram250_checked box18909_11_gram253_checked

private def box18909_11_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram248_right.bind (run row18909Orientation.signs 32 0x431040966094906360526532639143919351905153415031403163903210619460949174645321536052653274915491539143919351435190515341903150316390639591746052749154915341903150317194917465937491549153914391935190519531))).map Grid.toRows)
private def box18909_11_gram262_run0 : Option (Grid 12) := box18909_11_gram262_run0Rows.map Grid.ofRows
private theorem box18909_11_gram262_run0_eq : (box18909_11_gram248_right.bind (run row18909Orientation.signs 32 0x431040966094906360526532639143919351905153415031403163903210619460949174645321536052653274915491539143919351435190515341903150316390639591746052749154915341903150317194917465937491549153914391935190519531)) = box18909_11_gram262_run0 := by decide +kernel

private def box18909_11_gram262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram262_run0.bind (run row18909Orientation.signs 19 0x4310409660949063605265326391439193519051534150314031639032106194609491746453))).map Grid.toRows)
private def box18909_11_gram262_run32 : Option (Grid 12) := box18909_11_gram262_run32Rows.map Grid.ofRows
private theorem box18909_11_gram262_run32_eq : (box18909_11_gram262_run0.bind (run row18909Orientation.signs 19 0x4310409660949063605265326391439193519051534150314031639032106194609491746453)) = box18909_11_gram262_run32 := by decide +kernel

private theorem box18909_11_gram262_run : box18909_11_gram248_right.bind (run row18909Orientation.signs 51 0x431040966094906360526532639143919351905153415031403163903210619460949174645321536052653274915491539143919351435190515341903150316390639591746052749154915341903150317194917465937491549153914391935190519531) = box18909_11_gram262_run32 :=
  run_from_eq row18909Orientation.signs 32 19 0x431040966094906360526532639143919351905153415031403163903210619460949174645321536052653274915491539143919351435190515341903150316390639591746052749154915341903150317194917465937491549153914391935190519531 box18909_11_gram262_run0_eq (box18909_11_gram262_run32_eq)

def box18909_11_gram262 : Tree 12 := .close 51 0x431040966094906360526532639143919351905153415031403163903210619460949174645321536052653274915491539143919351435190515341903150316390639591746052749154915341903150317194917465937491549153914391935190519531
private theorem box18909_11_gram262_checked : box18909_11_gram262.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram248_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram262_run (by decide +kernel)

def box18909_11_gram248 : Tree 12 := .split 0 0x0 1 9 (111461825215968) box18909_11_gram249 box18909_11_gram262
private theorem box18909_11_gram248_checked : box18909_11_gram248.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram242_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram248_run box18909_11_gram248_left_eq box18909_11_gram248_right_eq box18909_11_gram249_checked box18909_11_gram262_checked

def box18909_11_gram242 : Tree 12 := .split 1 0x6397 5 9 (99410840429724) box18909_11_gram243 box18909_11_gram248
theorem box18909_11_gram242_checked : box18909_11_gram242.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram241_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram242_run box18909_11_gram242_left_eq box18909_11_gram242_right_eq box18909_11_gram243_checked box18909_11_gram248_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
