module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram2081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2057_right.bind (run row27686Orientation.signs 12 0x213032108273213032102130321021308073327187317031))).map Grid.toRows)
private def box27686_30_gram2081_run0 : Option (Grid 12) := box27686_30_gram2081_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2081_run0_eq : (box27686_30_gram2057_right.bind (run row27686Orientation.signs 12 0x213032108273213032102130321021308073327187317031)) = box27686_30_gram2081_run0 := by decide +kernel

private theorem box27686_30_gram2081_run : box27686_30_gram2057_right.bind (run row27686Orientation.signs 12 0x213032108273213032102130321021308073327187317031) = box27686_30_gram2081_run0 :=
  box27686_30_gram2081_run0_eq

private def box27686_30_gram2081_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2081_run0 0 0 1 10 (108467895340888) false).map Grid.toRows)
private def box27686_30_gram2081_left : Option (Grid 12) := box27686_30_gram2081_leftRows.map Grid.ofRows
private theorem box27686_30_gram2081_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2081_run0 0 0 1 10 (108467895340888) false = box27686_30_gram2081_left := by decide +kernel

private def box27686_30_gram2081_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2081_run0 0 0 1 10 (108467895340888) true).map Grid.toRows)
private def box27686_30_gram2081_right : Option (Grid 12) := box27686_30_gram2081_rightRows.map Grid.ofRows
private theorem box27686_30_gram2081_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2081_run0 0 0 1 10 (108467895340888) true = box27686_30_gram2081_right := by decide +kernel

private def box27686_30_gram2082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2081_left.bind (run row27686Orientation.signs 7 0x87a282a182a0a073a371a271a051))).map Grid.toRows)
private def box27686_30_gram2082_run0 : Option (Grid 12) := box27686_30_gram2082_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2082_run0_eq : (box27686_30_gram2081_left.bind (run row27686Orientation.signs 7 0x87a282a182a0a073a371a271a051)) = box27686_30_gram2082_run0 := by decide +kernel

private theorem box27686_30_gram2082_run : box27686_30_gram2081_left.bind (run row27686Orientation.signs 7 0x87a282a182a0a073a371a271a051) = box27686_30_gram2082_run0 :=
  box27686_30_gram2082_run0_eq

private def box27686_30_gram2082_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2082_run0 0 0 1 7 (-62734214503372) false).map Grid.toRows)
private def box27686_30_gram2082_left : Option (Grid 12) := box27686_30_gram2082_leftRows.map Grid.ofRows
private theorem box27686_30_gram2082_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2082_run0 0 0 1 7 (-62734214503372) false = box27686_30_gram2082_left := by decide +kernel

private def box27686_30_gram2082_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2082_run0 0 0 1 7 (-62734214503372) true).map Grid.toRows)
private def box27686_30_gram2082_right : Option (Grid 12) := box27686_30_gram2082_rightRows.map Grid.ofRows
private theorem box27686_30_gram2082_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2082_run0 0 0 1 7 (-62734214503372) true = box27686_30_gram2082_right := by decide +kernel

private def box27686_30_gram2083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2082_left.bind (run row27686Orientation.signs 32 0x862186b996b89675617597839843957143518621762184a082a084908173a07380739143615287a152a15471a271403198408230213084a7807387a275a182a1a471a3714371a2718271327176519731873175317031))).map Grid.toRows)
private def box27686_30_gram2083_run0 : Option (Grid 12) := box27686_30_gram2083_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2083_run0_eq : (box27686_30_gram2082_left.bind (run row27686Orientation.signs 32 0x862186b996b89675617597839843957143518621762184a082a084908173a07380739143615287a152a15471a271403198408230213084a7807387a275a182a1a471a3714371a2718271327176519731873175317031)) = box27686_30_gram2083_run0 := by decide +kernel

private def box27686_30_gram2083_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2083_run0.bind (run row27686Orientation.signs 11 0x862186b996b896756175978398439571435186217621))).map Grid.toRows)
private def box27686_30_gram2083_run32 : Option (Grid 12) := box27686_30_gram2083_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2083_run32_eq : (box27686_30_gram2083_run0.bind (run row27686Orientation.signs 11 0x862186b996b896756175978398439571435186217621)) = box27686_30_gram2083_run32 := by decide +kernel

private theorem box27686_30_gram2083_run : box27686_30_gram2082_left.bind (run row27686Orientation.signs 43 0x862186b996b89675617597839843957143518621762184a082a084908173a07380739143615287a152a15471a271403198408230213084a7807387a275a182a1a471a3714371a2718271327176519731873175317031) = box27686_30_gram2083_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x862186b996b89675617597839843957143518621762184a082a084908173a07380739143615287a152a15471a271403198408230213084a7807387a275a182a1a471a3714371a2718271327176519731873175317031 box27686_30_gram2083_run0_eq (box27686_30_gram2083_run32_eq)

def box27686_30_gram2083 : Tree 12 := .close 43 0x862186b996b89675617597839843957143518621762184a082a084908173a07380739143615287a152a15471a271403198408230213084a7807387a275a182a1a471a3714371a2718271327176519731873175317031
private theorem box27686_30_gram2083_checked : box27686_30_gram2083.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2082_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2083_run (by decide +kernel)

private def box27686_30_gram2084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2082_right.bind (run row27686Orientation.signs 9 0x4031602184a743a787a175a154a1a471a371))).map Grid.toRows)
private def box27686_30_gram2084_run0 : Option (Grid 12) := box27686_30_gram2084_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2084_run0_eq : (box27686_30_gram2082_right.bind (run row27686Orientation.signs 9 0x4031602184a743a787a175a154a1a471a371)) = box27686_30_gram2084_run0 := by decide +kernel

private theorem box27686_30_gram2084_run : box27686_30_gram2082_right.bind (run row27686Orientation.signs 9 0x4031602184a743a787a175a154a1a471a371) = box27686_30_gram2084_run0 :=
  box27686_30_gram2084_run0_eq

private def box27686_30_gram2084_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2084_run0 0 0 3 7 (109795548201526) false).map Grid.toRows)
private def box27686_30_gram2084_left : Option (Grid 12) := box27686_30_gram2084_leftRows.map Grid.ofRows
private theorem box27686_30_gram2084_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2084_run0 0 0 3 7 (109795548201526) false = box27686_30_gram2084_left := by decide +kernel

private def box27686_30_gram2084_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2084_run0 0 0 3 7 (109795548201526) true).map Grid.toRows)
private def box27686_30_gram2084_right : Option (Grid 12) := box27686_30_gram2084_rightRows.map Grid.ofRows
private theorem box27686_30_gram2084_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2084_run0 0 0 3 7 (109795548201526) true = box27686_30_gram2084_right := by decide +kernel

private def box27686_30_gram2085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2084_left.bind (run row27686Orientation.signs 32 0x826186b996b89675617597838621762198406175762184a08490984061a5765387a19571a621632061a5978382738173807387a1a621602184a082a061a58173a621615252a1a271527197312130403132709840a07380739143a371537143717031))).map Grid.toRows)
private def box27686_30_gram2085_run0 : Option (Grid 12) := box27686_30_gram2085_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2085_run0_eq : (box27686_30_gram2084_left.bind (run row27686Orientation.signs 32 0x826186b996b89675617597838621762198406175762184a08490984061a5765387a19571a621632061a5978382738173807387a1a621602184a082a061a58173a621615252a1a271527197312130403132709840a07380739143a371537143717031)) = box27686_30_gram2085_run0 := by decide +kernel

private def box27686_30_gram2085_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2085_run0.bind (run row27686Orientation.signs 17 0x826186b996b89675617597838621762198406175762184a08490984061a5765387a1))).map Grid.toRows)
private def box27686_30_gram2085_run32 : Option (Grid 12) := box27686_30_gram2085_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2085_run32_eq : (box27686_30_gram2085_run0.bind (run row27686Orientation.signs 17 0x826186b996b89675617597838621762198406175762184a08490984061a5765387a1)) = box27686_30_gram2085_run32 := by decide +kernel

private theorem box27686_30_gram2085_run : box27686_30_gram2084_left.bind (run row27686Orientation.signs 49 0x826186b996b89675617597838621762198406175762184a08490984061a5765387a19571a621632061a5978382738173807387a1a621602184a082a061a58173a621615252a1a271527197312130403132709840a07380739143a371537143717031) = box27686_30_gram2085_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x826186b996b89675617597838621762198406175762184a08490984061a5765387a19571a621632061a5978382738173807387a1a621602184a082a061a58173a621615252a1a271527197312130403132709840a07380739143a371537143717031 box27686_30_gram2085_run0_eq (box27686_30_gram2085_run32_eq)

def box27686_30_gram2085 : Tree 12 := .close 49 0x826186b996b89675617597838621762198406175762184a08490984061a5765387a19571a621632061a5978382738173807387a1a621602184a082a061a58173a621615252a1a271527197312130403132709840a07380739143a371537143717031
private theorem box27686_30_gram2085_checked : box27686_30_gram2085.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2084_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2085_run (by decide +kernel)

private def box27686_30_gram2086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2084_right.bind (run row27686Orientation.signs 32 0x856285a1527182618541862182a086b996b8967561759571a27197318621762182a098402130321097838073765391439043615287a152a14081a27152719541543184a0849098402130632043a78173a07380739143a37132717031))).map Grid.toRows)
private def box27686_30_gram2086_run0 : Option (Grid 12) := box27686_30_gram2086_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2086_run0_eq : (box27686_30_gram2084_right.bind (run row27686Orientation.signs 32 0x856285a1527182618541862182a086b996b8967561759571a27197318621762182a098402130321097838073765391439043615287a152a14081a27152719541543184a0849098402130632043a78173a07380739143a37132717031)) = box27686_30_gram2086_run0 := by decide +kernel

private def box27686_30_gram2086_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2086_run0.bind (run row27686Orientation.signs 14 0x856285a1527182618541862182a086b996b8967561759571a2719731))).map Grid.toRows)
private def box27686_30_gram2086_run32 : Option (Grid 12) := box27686_30_gram2086_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2086_run32_eq : (box27686_30_gram2086_run0.bind (run row27686Orientation.signs 14 0x856285a1527182618541862182a086b996b8967561759571a2719731)) = box27686_30_gram2086_run32 := by decide +kernel

private theorem box27686_30_gram2086_run : box27686_30_gram2084_right.bind (run row27686Orientation.signs 46 0x856285a1527182618541862182a086b996b8967561759571a27197318621762182a098402130321097838073765391439043615287a152a14081a27152719541543184a0849098402130632043a78173a07380739143a37132717031) = box27686_30_gram2086_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x856285a1527182618541862182a086b996b8967561759571a27197318621762182a098402130321097838073765391439043615287a152a14081a27152719541543184a0849098402130632043a78173a07380739143a37132717031 box27686_30_gram2086_run0_eq (box27686_30_gram2086_run32_eq)

def box27686_30_gram2086 : Tree 12 := .close 46 0x856285a1527182618541862182a086b996b8967561759571a27197318621762182a098402130321097838073765391439043615287a152a14081a27152719541543184a0849098402130632043a78173a07380739143a37132717031
private theorem box27686_30_gram2086_checked : box27686_30_gram2086.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2084_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2086_run (by decide +kernel)

def box27686_30_gram2084 : Tree 12 := .split 9 0x4031602184a743a787a175a154a1a471a371 3 7 (109795548201526) box27686_30_gram2085 box27686_30_gram2086
private theorem box27686_30_gram2084_checked : box27686_30_gram2084.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2082_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2084_run box27686_30_gram2084_left_eq box27686_30_gram2084_right_eq box27686_30_gram2085_checked box27686_30_gram2086_checked

def box27686_30_gram2082 : Tree 12 := .split 7 0x87a282a182a0a073a371a271a051 1 7 (-62734214503372) box27686_30_gram2083 box27686_30_gram2084
private theorem box27686_30_gram2082_checked : box27686_30_gram2082.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2081_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2082_run box27686_30_gram2082_left_eq box27686_30_gram2082_right_eq box27686_30_gram2083_checked box27686_30_gram2084_checked

private def box27686_30_gram2087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2081_right.bind (run row27686Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27686_30_gram2087_run0 : Option (Grid 12) := box27686_30_gram2087_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2087_run0_eq : (box27686_30_gram2081_right.bind (run row27686Orientation.signs 1 0xa051)) = box27686_30_gram2087_run0 := by decide +kernel

private theorem box27686_30_gram2087_run : box27686_30_gram2081_right.bind (run row27686Orientation.signs 1 0xa051) = box27686_30_gram2087_run0 :=
  box27686_30_gram2087_run0_eq

private def box27686_30_gram2087_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2087_run0 0 0 1 7 (-62734214503372) false).map Grid.toRows)
private def box27686_30_gram2087_left : Option (Grid 12) := box27686_30_gram2087_leftRows.map Grid.ofRows
private theorem box27686_30_gram2087_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2087_run0 0 0 1 7 (-62734214503372) false = box27686_30_gram2087_left := by decide +kernel

private def box27686_30_gram2087_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2087_run0 0 0 1 7 (-62734214503372) true).map Grid.toRows)
private def box27686_30_gram2087_right : Option (Grid 12) := box27686_30_gram2087_rightRows.map Grid.ofRows
private theorem box27686_30_gram2087_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2087_run0 0 0 1 7 (-62734214503372) true = box27686_30_gram2087_right := by decide +kernel

private def box27686_30_gram2088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2087_left.bind (run row27686Orientation.signs 32 0x86b996b898b686a5a6759675975398439543854343515431a621762184a02130321061758493a07380736152763254715371a271527143514051954198a087a0a9402130632043a7a375a0738073607350737653637275a1a4715471a3716371537132717651705175317031))).map Grid.toRows)
private def box27686_30_gram2088_run0 : Option (Grid 12) := box27686_30_gram2088_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2088_run0_eq : (box27686_30_gram2087_left.bind (run row27686Orientation.signs 32 0x86b996b898b686a5a6759675975398439543854343515431a621762184a02130321061758493a07380736152763254715371a271527143514051954198a087a0a9402130632043a7a375a0738073607350737653637275a1a4715471a3716371537132717651705175317031)) = box27686_30_gram2088_run0 := by decide +kernel

private def box27686_30_gram2088_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2088_run0.bind (run row27686Orientation.signs 22 0x86b996b898b686a5a6759675975398439543854343515431a621762184a02130321061758493a07380736152))).map Grid.toRows)
private def box27686_30_gram2088_run32 : Option (Grid 12) := box27686_30_gram2088_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2088_run32_eq : (box27686_30_gram2088_run0.bind (run row27686Orientation.signs 22 0x86b996b898b686a5a6759675975398439543854343515431a621762184a02130321061758493a07380736152)) = box27686_30_gram2088_run32 := by decide +kernel

private theorem box27686_30_gram2088_run : box27686_30_gram2087_left.bind (run row27686Orientation.signs 54 0x86b996b898b686a5a6759675975398439543854343515431a621762184a02130321061758493a07380736152763254715371a271527143514051954198a087a0a9402130632043a7a375a0738073607350737653637275a1a4715471a3716371537132717651705175317031) = box27686_30_gram2088_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x86b996b898b686a5a6759675975398439543854343515431a621762184a02130321061758493a07380736152763254715371a271527143514051954198a087a0a9402130632043a7a375a0738073607350737653637275a1a4715471a3716371537132717651705175317031 box27686_30_gram2088_run0_eq (box27686_30_gram2088_run32_eq)

def box27686_30_gram2088 : Tree 12 := .close 54 0x86b996b898b686a5a6759675975398439543854343515431a621762184a02130321061758493a07380736152763254715371a271527143514051954198a087a0a9402130632043a7a375a0738073607350737653637275a1a4715471a3716371537132717651705175317031
private theorem box27686_30_gram2088_checked : box27686_30_gram2088.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2087_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2088_run (by decide +kernel)

private def box27686_30_gram2089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2087_right.bind (run row27686Orientation.signs 19 0x6320602198a03270a9408073615252717051403143a787a3a07375a154a152a1a471a3717031))).map Grid.toRows)
private def box27686_30_gram2089_run0 : Option (Grid 12) := box27686_30_gram2089_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2089_run0_eq : (box27686_30_gram2087_right.bind (run row27686Orientation.signs 19 0x6320602198a03270a9408073615252717051403143a787a3a07375a154a152a1a471a3717031)) = box27686_30_gram2089_run0 := by decide +kernel

private theorem box27686_30_gram2089_run : box27686_30_gram2087_right.bind (run row27686Orientation.signs 19 0x6320602198a03270a9408073615252717051403143a787a3a07375a154a152a1a471a3717031) = box27686_30_gram2089_run0 :=
  box27686_30_gram2089_run0_eq

private def box27686_30_gram2089_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2089_run0 0 0 3 7 (109795548201526) false).map Grid.toRows)
private def box27686_30_gram2089_left : Option (Grid 12) := box27686_30_gram2089_leftRows.map Grid.ofRows
private theorem box27686_30_gram2089_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2089_run0 0 0 3 7 (109795548201526) false = box27686_30_gram2089_left := by decide +kernel

private def box27686_30_gram2089_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2089_run0 0 0 3 7 (109795548201526) true).map Grid.toRows)
private def box27686_30_gram2089_right : Option (Grid 12) := box27686_30_gram2089_rightRows.map Grid.ofRows
private theorem box27686_30_gram2089_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2089_run0 0 0 3 7 (109795548201526) true = box27686_30_gram2089_right := by decide +kernel

private def box27686_30_gram2090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2089_left.bind (run row27686Orientation.signs 32 0x826182a086b996b896756175984380438621762184a082a086b99675617598438043762184a061a57653804395719741a62184a0213063208043615252a1a27195415431403184a03270213043a784935273a0739143a3715371437170313270))).map Grid.toRows)
private def box27686_30_gram2090_run0 : Option (Grid 12) := box27686_30_gram2090_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2090_run0_eq : (box27686_30_gram2089_left.bind (run row27686Orientation.signs 32 0x826182a086b996b896756175984380438621762184a082a086b99675617598438043762184a061a57653804395719741a62184a0213063208043615252a1a27195415431403184a03270213043a784935273a0739143a3715371437170313270)) = box27686_30_gram2090_run0 := by decide +kernel

private def box27686_30_gram2090_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2090_run0.bind (run row27686Orientation.signs 16 0x826182a086b996b896756175984380438621762184a082a086b9967561759843))).map Grid.toRows)
private def box27686_30_gram2090_run32 : Option (Grid 12) := box27686_30_gram2090_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2090_run32_eq : (box27686_30_gram2090_run0.bind (run row27686Orientation.signs 16 0x826182a086b996b896756175984380438621762184a082a086b9967561759843)) = box27686_30_gram2090_run32 := by decide +kernel

private theorem box27686_30_gram2090_run : box27686_30_gram2089_left.bind (run row27686Orientation.signs 48 0x826182a086b996b896756175984380438621762184a082a086b99675617598438043762184a061a57653804395719741a62184a0213063208043615252a1a27195415431403184a03270213043a784935273a0739143a3715371437170313270) = box27686_30_gram2090_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x826182a086b996b896756175984380438621762184a082a086b99675617598438043762184a061a57653804395719741a62184a0213063208043615252a1a27195415431403184a03270213043a784935273a0739143a3715371437170313270 box27686_30_gram2090_run0_eq (box27686_30_gram2090_run32_eq)

def box27686_30_gram2090 : Tree 12 := .close 48 0x826182a086b996b896756175984380438621762184a082a086b99675617598438043762184a061a57653804395719741a62184a0213063208043615252a1a27195415431403184a03270213043a784935273a0739143a3715371437170313270
private theorem box27686_30_gram2090_checked : box27686_30_gram2090.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2089_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2090_run (by decide +kernel)

private def box27686_30_gram2091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2089_right.bind (run row27686Orientation.signs 32 0x862182a086b996b8967561758193975398438043a27195418621762184a082a0213043a761759143804361527632a271a451543184a0849032702130632043a7a07380737653a37163715371327175317031))).map Grid.toRows)
private def box27686_30_gram2091_run0 : Option (Grid 12) := box27686_30_gram2091_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2091_run0_eq : (box27686_30_gram2089_right.bind (run row27686Orientation.signs 32 0x862182a086b996b8967561758193975398438043a27195418621762184a082a0213043a761759143804361527632a271a451543184a0849032702130632043a7a07380737653a37163715371327175317031)) = box27686_30_gram2091_run0 := by decide +kernel

private def box27686_30_gram2091_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2091_run0.bind (run row27686Orientation.signs 9 0x862182a086b996b896756175819397539843))).map Grid.toRows)
private def box27686_30_gram2091_run32 : Option (Grid 12) := box27686_30_gram2091_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2091_run32_eq : (box27686_30_gram2091_run0.bind (run row27686Orientation.signs 9 0x862182a086b996b896756175819397539843)) = box27686_30_gram2091_run32 := by decide +kernel

private theorem box27686_30_gram2091_run : box27686_30_gram2089_right.bind (run row27686Orientation.signs 41 0x862182a086b996b8967561758193975398438043a27195418621762184a082a0213043a761759143804361527632a271a451543184a0849032702130632043a7a07380737653a37163715371327175317031) = box27686_30_gram2091_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x862182a086b996b8967561758193975398438043a27195418621762184a082a0213043a761759143804361527632a271a451543184a0849032702130632043a7a07380737653a37163715371327175317031 box27686_30_gram2091_run0_eq (box27686_30_gram2091_run32_eq)

def box27686_30_gram2091 : Tree 12 := .close 41 0x862182a086b996b8967561758193975398438043a27195418621762184a082a0213043a761759143804361527632a271a451543184a0849032702130632043a7a07380737653a37163715371327175317031
private theorem box27686_30_gram2091_checked : box27686_30_gram2091.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2089_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2091_run (by decide +kernel)

def box27686_30_gram2089 : Tree 12 := .split 19 0x6320602198a03270a9408073615252717051403143a787a3a07375a154a152a1a471a3717031 3 7 (109795548201526) box27686_30_gram2090 box27686_30_gram2091
private theorem box27686_30_gram2089_checked : box27686_30_gram2089.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2087_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2089_run box27686_30_gram2089_left_eq box27686_30_gram2089_right_eq box27686_30_gram2090_checked box27686_30_gram2091_checked

def box27686_30_gram2087 : Tree 12 := .split 1 0xa051 1 7 (-62734214503372) box27686_30_gram2088 box27686_30_gram2089
private theorem box27686_30_gram2087_checked : box27686_30_gram2087.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2081_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2087_run box27686_30_gram2087_left_eq box27686_30_gram2087_right_eq box27686_30_gram2088_checked box27686_30_gram2089_checked

def box27686_30_gram2081 : Tree 12 := .split 12 0x213032108273213032102130321021308073327187317031 1 10 (108467895340888) box27686_30_gram2082 box27686_30_gram2087
theorem box27686_30_gram2081_checked : box27686_30_gram2081.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2057_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2081_run box27686_30_gram2081_left_eq box27686_30_gram2081_right_eq box27686_30_gram2082_checked box27686_30_gram2087_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
