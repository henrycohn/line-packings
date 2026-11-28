module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_6_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram831_right.bind (run row27686Orientation.signs 5 0x21303210217332102173))).map Grid.toRows)
private def box27686_6_gram855_run0 : Option (Grid 12) := box27686_6_gram855_run0Rows.map Grid.ofRows
private theorem box27686_6_gram855_run0_eq : (box27686_6_gram831_right.bind (run row27686Orientation.signs 5 0x21303210217332102173)) = box27686_6_gram855_run0 := by decide +kernel

private theorem box27686_6_gram855_run : box27686_6_gram831_right.bind (run row27686Orientation.signs 5 0x21303210217332102173) = box27686_6_gram855_run0 :=
  box27686_6_gram855_run0_eq

private def box27686_6_gram855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram855_run0 0 0 1 10 (134486167441727) false).map Grid.toRows)
private def box27686_6_gram855_left : Option (Grid 12) := box27686_6_gram855_leftRows.map Grid.ofRows
private theorem box27686_6_gram855_left_eq : splitChild? row27686Orientation.signs box27686_6_gram855_run0 0 0 1 10 (134486167441727) false = box27686_6_gram855_left := by decide +kernel

private def box27686_6_gram855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram855_run0 0 0 1 10 (134486167441727) true).map Grid.toRows)
private def box27686_6_gram855_right : Option (Grid 12) := box27686_6_gram855_rightRows.map Grid.ofRows
private theorem box27686_6_gram855_right_eq : splitChild? row27686Orientation.signs box27686_6_gram855_run0 0 0 1 10 (134486167441727) true = box27686_6_gram855_right := by decide +kernel

private def box27686_6_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram855_left.bind (run row27686Orientation.signs 4 0x87a175a154a1a471))).map Grid.toRows)
private def box27686_6_gram856_run0 : Option (Grid 12) := box27686_6_gram856_run0Rows.map Grid.ofRows
private theorem box27686_6_gram856_run0_eq : (box27686_6_gram855_left.bind (run row27686Orientation.signs 4 0x87a175a154a1a471)) = box27686_6_gram856_run0 := by decide +kernel

private theorem box27686_6_gram856_run : box27686_6_gram855_left.bind (run row27686Orientation.signs 4 0x87a175a154a1a471) = box27686_6_gram856_run0 :=
  box27686_6_gram856_run0_eq

private def box27686_6_gram856_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram856_run0 0 0 3 7 (72239506832321) false).map Grid.toRows)
private def box27686_6_gram856_left : Option (Grid 12) := box27686_6_gram856_leftRows.map Grid.ofRows
private theorem box27686_6_gram856_left_eq : splitChild? row27686Orientation.signs box27686_6_gram856_run0 0 0 3 7 (72239506832321) false = box27686_6_gram856_left := by decide +kernel

private def box27686_6_gram856_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram856_run0 0 0 3 7 (72239506832321) true).map Grid.toRows)
private def box27686_6_gram856_right : Option (Grid 12) := box27686_6_gram856_rightRows.map Grid.ofRows
private theorem box27686_6_gram856_right_eq : splitChild? row27686Orientation.signs box27686_6_gram856_run0 0 0 3 7 (72239506832321) true = box27686_6_gram856_right := by decide +kernel

private def box27686_6_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram856_left.bind (run row27686Orientation.signs 25 0x6175762161a576536352a6212130321061a5a2735273a653635221306320321052732130321043a721736072a37153717031))).map Grid.toRows)
private def box27686_6_gram857_run0 : Option (Grid 12) := box27686_6_gram857_run0Rows.map Grid.ofRows
private theorem box27686_6_gram857_run0_eq : (box27686_6_gram856_left.bind (run row27686Orientation.signs 25 0x6175762161a576536352a6212130321061a5a2735273a653635221306320321052732130321043a721736072a37153717031)) = box27686_6_gram857_run0 := by decide +kernel

private theorem box27686_6_gram857_run : box27686_6_gram856_left.bind (run row27686Orientation.signs 25 0x6175762161a576536352a6212130321061a5a2735273a653635221306320321052732130321043a721736072a37153717031) = box27686_6_gram857_run0 :=
  box27686_6_gram857_run0_eq

private def box27686_6_gram857_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram857_run0 0 0 1 7 (-28594055385151) false).map Grid.toRows)
private def box27686_6_gram857_left : Option (Grid 12) := box27686_6_gram857_leftRows.map Grid.ofRows
private theorem box27686_6_gram857_left_eq : splitChild? row27686Orientation.signs box27686_6_gram857_run0 0 0 1 7 (-28594055385151) false = box27686_6_gram857_left := by decide +kernel

private def box27686_6_gram857_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram857_run0 0 0 1 7 (-28594055385151) true).map Grid.toRows)
private def box27686_6_gram857_right : Option (Grid 12) := box27686_6_gram857_rightRows.map Grid.ofRows
private theorem box27686_6_gram857_right_eq : splitChild? row27686Orientation.signs box27686_6_gram857_run0 0 0 1 7 (-28594055385151) true = box27686_6_gram857_right := by decide +kernel

private def box27686_6_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram857_left.bind (run row27686Orientation.signs 20 0x7632768186b963b996b8b39898b6817398719671867163719731617587a3914375a1a37143717621))).map Grid.toRows)
private def box27686_6_gram858_run0 : Option (Grid 12) := box27686_6_gram858_run0Rows.map Grid.ofRows
private theorem box27686_6_gram858_run0_eq : (box27686_6_gram857_left.bind (run row27686Orientation.signs 20 0x7632768186b963b996b8b39898b6817398719671867163719731617587a3914375a1a37143717621)) = box27686_6_gram858_run0 := by decide +kernel

private theorem box27686_6_gram858_run : box27686_6_gram857_left.bind (run row27686Orientation.signs 20 0x7632768186b963b996b8b39898b6817398719671867163719731617587a3914375a1a37143717621) = box27686_6_gram858_run0 :=
  box27686_6_gram858_run0_eq

def box27686_6_gram858 : Tree 12 := .close 20 0x7632768186b963b996b8b39898b6817398719671867163719731617587a3914375a1a37143717621
private theorem box27686_6_gram858_checked : box27686_6_gram858.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram857_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram858_run (by decide +kernel)

private def box27686_6_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram857_right.bind (run row27686Orientation.signs 32 0x63b8b39898b686a5637585a375a3a382a372a671826185417621984096402130321084a764a561a58573a273827381738073a6718671847164715371876140317621602121303210617587a3217375a1a4715471a371437170317621))).map Grid.toRows)
private def box27686_6_gram859_run0 : Option (Grid 12) := box27686_6_gram859_run0Rows.map Grid.ofRows
private theorem box27686_6_gram859_run0_eq : (box27686_6_gram857_right.bind (run row27686Orientation.signs 32 0x63b8b39898b686a5637585a375a3a382a372a671826185417621984096402130321084a764a561a58573a273827381738073a6718671847164715371876140317621602121303210617587a3217375a1a4715471a371437170317621)) = box27686_6_gram859_run0 := by decide +kernel

private def box27686_6_gram859_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram859_run0.bind (run row27686Orientation.signs 14 0x63b8b39898b686a5637585a375a3a382a372a6718261854176219840))).map Grid.toRows)
private def box27686_6_gram859_run32 : Option (Grid 12) := box27686_6_gram859_run32Rows.map Grid.ofRows
private theorem box27686_6_gram859_run32_eq : (box27686_6_gram859_run0.bind (run row27686Orientation.signs 14 0x63b8b39898b686a5637585a375a3a382a372a6718261854176219840)) = box27686_6_gram859_run32 := by decide +kernel

private theorem box27686_6_gram859_run : box27686_6_gram857_right.bind (run row27686Orientation.signs 46 0x63b8b39898b686a5637585a375a3a382a372a671826185417621984096402130321084a764a561a58573a273827381738073a6718671847164715371876140317621602121303210617587a3217375a1a4715471a371437170317621) = box27686_6_gram859_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x63b8b39898b686a5637585a375a3a382a372a671826185417621984096402130321084a764a561a58573a273827381738073a6718671847164715371876140317621602121303210617587a3217375a1a4715471a371437170317621 box27686_6_gram859_run0_eq (box27686_6_gram859_run32_eq)

def box27686_6_gram859 : Tree 12 := .close 46 0x63b8b39898b686a5637585a375a3a382a372a671826185417621984096402130321084a764a561a58573a273827381738073a6718671847164715371876140317621602121303210617587a3217375a1a4715471a371437170317621
private theorem box27686_6_gram859_checked : box27686_6_gram859.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram857_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram859_run (by decide +kernel)

def box27686_6_gram857 : Tree 12 := .split 25 0x6175762161a576536352a6212130321061a5a2735273a653635221306320321052732130321043a721736072a37153717031 1 7 (-28594055385151) box27686_6_gram858 box27686_6_gram859
private theorem box27686_6_gram857_checked : box27686_6_gram857.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram856_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram857_run box27686_6_gram857_left_eq box27686_6_gram857_right_eq box27686_6_gram858_checked box27686_6_gram859_checked

private def box27686_6_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram856_right.bind (run row27686Orientation.signs 5 0x2130321043a72173a371))).map Grid.toRows)
private def box27686_6_gram860_run0 : Option (Grid 12) := box27686_6_gram860_run0Rows.map Grid.ofRows
private theorem box27686_6_gram860_run0_eq : (box27686_6_gram856_right.bind (run row27686Orientation.signs 5 0x2130321043a72173a371)) = box27686_6_gram860_run0 := by decide +kernel

private theorem box27686_6_gram860_run : box27686_6_gram856_right.bind (run row27686Orientation.signs 5 0x2130321043a72173a371) = box27686_6_gram860_run0 :=
  box27686_6_gram860_run0_eq

private def box27686_6_gram860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram860_run0 0 0 1 7 (-28594055385151) false).map Grid.toRows)
private def box27686_6_gram860_left : Option (Grid 12) := box27686_6_gram860_leftRows.map Grid.ofRows
private theorem box27686_6_gram860_left_eq : splitChild? row27686Orientation.signs box27686_6_gram860_run0 0 0 1 7 (-28594055385151) false = box27686_6_gram860_left := by decide +kernel

private def box27686_6_gram860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram860_run0 0 0 1 7 (-28594055385151) true).map Grid.toRows)
private def box27686_6_gram860_right : Option (Grid 12) := box27686_6_gram860_rightRows.map Grid.ofRows
private theorem box27686_6_gram860_right_eq : splitChild? row27686Orientation.signs box27686_6_gram860_run0 0 0 1 7 (-28594055385151) true = box27686_6_gram860_right := by decide +kernel

private def box27686_6_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram860_left.bind (run row27686Orientation.signs 7 0x403132709143a072537143717031))).map Grid.toRows)
private def box27686_6_gram861_run0 : Option (Grid 12) := box27686_6_gram861_run0Rows.map Grid.ofRows
private theorem box27686_6_gram861_run0_eq : (box27686_6_gram860_left.bind (run row27686Orientation.signs 7 0x403132709143a072537143717031)) = box27686_6_gram861_run0 := by decide +kernel

private theorem box27686_6_gram861_run : box27686_6_gram860_left.bind (run row27686Orientation.signs 7 0x403132709143a072537143717031) = box27686_6_gram861_run0 :=
  box27686_6_gram861_run0_eq

private def box27686_6_gram861_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram861_run0 0 0 1 10 (122720377213218) false).map Grid.toRows)
private def box27686_6_gram861_left : Option (Grid 12) := box27686_6_gram861_leftRows.map Grid.ofRows
private theorem box27686_6_gram861_left_eq : splitChild? row27686Orientation.signs box27686_6_gram861_run0 0 0 1 10 (122720377213218) false = box27686_6_gram861_left := by decide +kernel

private def box27686_6_gram861_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram861_run0 0 0 1 10 (122720377213218) true).map Grid.toRows)
private def box27686_6_gram861_right : Option (Grid 12) := box27686_6_gram861_rightRows.map Grid.ofRows
private theorem box27686_6_gram861_right_eq : splitChild? row27686Orientation.signs box27686_6_gram861_run0 0 0 1 10 (122720377213218) true = box27686_6_gram861_right := by decide +kernel

private def box27686_6_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram861_left.bind (run row27686Orientation.signs 32 0x98b69675978387a19671867195717621984096b861a58193978387a184a19541a6218621984061a584938193827321738073a65376539143635232a09840632084a743a787a3a2735273a0738073607287a175a154a1a471a371))).map Grid.toRows)
private def box27686_6_gram862_run0 : Option (Grid 12) := box27686_6_gram862_run0Rows.map Grid.ofRows
private theorem box27686_6_gram862_run0_eq : (box27686_6_gram861_left.bind (run row27686Orientation.signs 32 0x98b69675978387a19671867195717621984096b861a58193978387a184a19541a6218621984061a584938193827321738073a65376539143635232a09840632084a743a787a3a2735273a0738073607287a175a154a1a471a371)) = box27686_6_gram862_run0 := by decide +kernel

private def box27686_6_gram862_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram862_run0.bind (run row27686Orientation.signs 13 0x98b69675978387a19671867195717621984096b861a581939783))).map Grid.toRows)
private def box27686_6_gram862_run32 : Option (Grid 12) := box27686_6_gram862_run32Rows.map Grid.ofRows
private theorem box27686_6_gram862_run32_eq : (box27686_6_gram862_run0.bind (run row27686Orientation.signs 13 0x98b69675978387a19671867195717621984096b861a581939783)) = box27686_6_gram862_run32 := by decide +kernel

private theorem box27686_6_gram862_run : box27686_6_gram861_left.bind (run row27686Orientation.signs 45 0x98b69675978387a19671867195717621984096b861a58193978387a184a19541a6218621984061a584938193827321738073a65376539143635232a09840632084a743a787a3a2735273a0738073607287a175a154a1a471a371) = box27686_6_gram862_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x98b69675978387a19671867195717621984096b861a58193978387a184a19541a6218621984061a584938193827321738073a65376539143635232a09840632084a743a787a3a2735273a0738073607287a175a154a1a471a371 box27686_6_gram862_run0_eq (box27686_6_gram862_run32_eq)

def box27686_6_gram862 : Tree 12 := .close 45 0x98b69675978387a19671867195717621984096b861a58193978387a184a19541a6218621984061a584938193827321738073a65376539143635232a09840632084a743a787a3a2735273a0738073607287a175a154a1a471a371
private theorem box27686_6_gram862_checked : box27686_6_gram862.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram861_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram862_run (by decide +kernel)

private def box27686_6_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram861_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759783967186719571762198a0a94021a761a5a27381732173a07380739753a653765395436352547153717051954132a0632087a3a2735273a0735073607287a175a1a471a371))).map Grid.toRows)
private def box27686_6_gram863_run0 : Option (Grid 12) := box27686_6_gram863_run0Rows.map Grid.ofRows
private theorem box27686_6_gram863_run0_eq : (box27686_6_gram861_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759783967186719571762198a0a94021a761a5a27381732173a07380739753a653765395436352547153717051954132a0632087a3a2735273a0735073607287a175a1a471a371)) = box27686_6_gram863_run0 := by decide +kernel

private def box27686_6_gram863_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram863_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b696756375978396718671))).map Grid.toRows)
private def box27686_6_gram863_run32 : Option (Grid 12) := box27686_6_gram863_run32Rows.map Grid.ofRows
private theorem box27686_6_gram863_run32_eq : (box27686_6_gram863_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b696756375978396718671)) = box27686_6_gram863_run32 := by decide +kernel

private theorem box27686_6_gram863_run : box27686_6_gram861_right.bind (run row27686Orientation.signs 41 0x63b996b8b39898b6967563759783967186719571762198a0a94021a761a5a27381732173a07380739753a653765395436352547153717051954132a0632087a3a2735273a0735073607287a175a1a471a371) = box27686_6_gram863_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x63b996b8b39898b6967563759783967186719571762198a0a94021a761a5a27381732173a07380739753a653765395436352547153717051954132a0632087a3a2735273a0735073607287a175a1a471a371 box27686_6_gram863_run0_eq (box27686_6_gram863_run32_eq)

def box27686_6_gram863 : Tree 12 := .close 41 0x63b996b8b39898b6967563759783967186719571762198a0a94021a761a5a27381732173a07380739753a653765395436352547153717051954132a0632087a3a2735273a0735073607287a175a1a471a371
private theorem box27686_6_gram863_checked : box27686_6_gram863.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram861_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram863_run (by decide +kernel)

def box27686_6_gram861 : Tree 12 := .split 7 0x403132709143a072537143717031 1 10 (122720377213218) box27686_6_gram862 box27686_6_gram863
private theorem box27686_6_gram861_checked : box27686_6_gram861.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram860_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram861_run box27686_6_gram861_left_eq box27686_6_gram861_right_eq box27686_6_gram862_checked box27686_6_gram863_checked

private def box27686_6_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram860_right.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39843a798b6a3829671867164718261984096b898b69675617587a38173807384a2a372607287329671867182618621762198a0a9402130321082a742a7617587a382a3a273827342738173a07380739753a372a07276212130321061a5a273a6537653635295414031974021306320321084a743a7a97487a3527321739143607287a175a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_6_gram864_run0 : Option (Grid 12) := box27686_6_gram864_run0Rows.map Grid.ofRows
private theorem box27686_6_gram864_run0_eq : (box27686_6_gram860_right.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39843a798b6a3829671867164718261984096b898b69675617587a38173807384a2a372607287329671867182618621762198a0a9402130321082a742a7617587a382a3a273827342738173a07380739753a372a07276212130321061a5a273a6537653635295414031974021306320321084a743a7a97487a3527321739143607287a175a1a4715471a371537143717031)) = box27686_6_gram864_run0 := by decide +kernel

private def box27686_6_gram864_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram864_run0.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39843a798b6a3829671867164718261984096b898b69675617587a38173807384a2a372607287329671867182618621762198a0a9402130321082a742a7617587a382a3a273827342738173a07380739753))).map Grid.toRows)
private def box27686_6_gram864_run32 : Option (Grid 12) := box27686_6_gram864_run32Rows.map Grid.ofRows
private theorem box27686_6_gram864_run32_eq : (box27686_6_gram864_run0.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39843a798b6a3829671867164718261984096b898b69675617587a38173807384a2a372607287329671867182618621762198a0a9402130321082a742a7617587a382a3a273827342738173a07380739753)) = box27686_6_gram864_run32 := by decide +kernel

private def box27686_6_gram864_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram864_run32.bind (run row27686Orientation.signs 13 0x6431649063b996b8b39843a798b6a38296718671647182619840))).map Grid.toRows)
private def box27686_6_gram864_run64 : Option (Grid 12) := box27686_6_gram864_run64Rows.map Grid.ofRows
private theorem box27686_6_gram864_run64_eq : (box27686_6_gram864_run32.bind (run row27686Orientation.signs 13 0x6431649063b996b8b39843a798b6a38296718671647182619840)) = box27686_6_gram864_run64 := by decide +kernel

private theorem box27686_6_gram864_run : box27686_6_gram860_right.bind (run row27686Orientation.signs 77 0x6431649063b996b8b39843a798b6a3829671867164718261984096b898b69675617587a38173807384a2a372607287329671867182618621762198a0a9402130321082a742a7617587a382a3a273827342738173a07380739753a372a07276212130321061a5a273a6537653635295414031974021306320321084a743a7a97487a3527321739143607287a175a1a4715471a371537143717031) = box27686_6_gram864_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x6431649063b996b8b39843a798b6a3829671867164718261984096b898b69675617587a38173807384a2a372607287329671867182618621762198a0a9402130321082a742a7617587a382a3a273827342738173a07380739753a372a07276212130321061a5a273a6537653635295414031974021306320321084a743a7a97487a3527321739143607287a175a1a4715471a371537143717031 box27686_6_gram864_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x6431649063b996b8b39843a798b6a3829671867164718261984096b898b69675617587a38173807384a2a372607287329671867182618621762198a0a9402130321082a742a7617587a382a3a273827342738173a07380739753 box27686_6_gram864_run32_eq (box27686_6_gram864_run64_eq))

def box27686_6_gram864 : Tree 12 := .close 77 0x6431649063b996b8b39843a798b6a3829671867164718261984096b898b69675617587a38173807384a2a372607287329671867182618621762198a0a9402130321082a742a7617587a382a3a273827342738173a07380739753a372a07276212130321061a5a273a6537653635295414031974021306320321084a743a7a97487a3527321739143607287a175a1a4715471a371537143717031
private theorem box27686_6_gram864_checked : box27686_6_gram864.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram860_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram864_run (by decide +kernel)

def box27686_6_gram860 : Tree 12 := .split 5 0x2130321043a72173a371 1 7 (-28594055385151) box27686_6_gram861 box27686_6_gram864
private theorem box27686_6_gram860_checked : box27686_6_gram860.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram856_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram860_run box27686_6_gram860_left_eq box27686_6_gram860_right_eq box27686_6_gram861_checked box27686_6_gram864_checked

def box27686_6_gram856 : Tree 12 := .split 4 0x87a175a154a1a471 3 7 (72239506832321) box27686_6_gram857 box27686_6_gram860
private theorem box27686_6_gram856_checked : box27686_6_gram856.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram855_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram856_run box27686_6_gram856_left_eq box27686_6_gram856_right_eq box27686_6_gram857_checked box27686_6_gram860_checked

private def box27686_6_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram855_right.bind (run row27686Orientation.signs 32 0x21a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a2732130321021a7a273a3722130321021a7a273a3722130321021a7a2732130321021a7a27392302130321082a721a7a974a27387a175a154a1a471a371))).map Grid.toRows)
private def box27686_6_gram865_run0 : Option (Grid 12) := box27686_6_gram865_run0Rows.map Grid.ofRows
private theorem box27686_6_gram865_run0_eq : (box27686_6_gram855_right.bind (run row27686Orientation.signs 32 0x21a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a2732130321021a7a273a3722130321021a7a273a3722130321021a7a2732130321021a7a27392302130321082a721a7a974a27387a175a154a1a471a371)) = box27686_6_gram865_run0 := by decide +kernel

private def box27686_6_gram865_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram865_run0.bind (run row27686Orientation.signs 25 0x21a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a37221303210))).map Grid.toRows)
private def box27686_6_gram865_run32 : Option (Grid 12) := box27686_6_gram865_run32Rows.map Grid.ofRows
private theorem box27686_6_gram865_run32_eq : (box27686_6_gram865_run0.bind (run row27686Orientation.signs 25 0x21a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a37221303210)) = box27686_6_gram865_run32 := by decide +kernel

private theorem box27686_6_gram865_run : box27686_6_gram855_right.bind (run row27686Orientation.signs 57 0x21a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a2732130321021a7a273a3722130321021a7a273a3722130321021a7a2732130321021a7a27392302130321082a721a7a974a27387a175a154a1a471a371) = box27686_6_gram865_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x21a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a2732130321021a7a273a3722130321021a7a273a3722130321021a7a2732130321021a7a27392302130321082a721a7a974a27387a175a154a1a471a371 box27686_6_gram865_run0_eq (box27686_6_gram865_run32_eq)

private def box27686_6_gram865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram865_run32 0 0 3 7 (72239506832321) false).map Grid.toRows)
private def box27686_6_gram865_left : Option (Grid 12) := box27686_6_gram865_leftRows.map Grid.ofRows
private theorem box27686_6_gram865_left_eq : splitChild? row27686Orientation.signs box27686_6_gram865_run32 0 0 3 7 (72239506832321) false = box27686_6_gram865_left := by decide +kernel

private def box27686_6_gram865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram865_run32 0 0 3 7 (72239506832321) true).map Grid.toRows)
private def box27686_6_gram865_right : Option (Grid 12) := box27686_6_gram865_rightRows.map Grid.ofRows
private theorem box27686_6_gram865_right_eq : splitChild? row27686Orientation.signs box27686_6_gram865_run32 0 0 3 7 (72239506832321) true = box27686_6_gram865_right := by decide +kernel

private def box27686_6_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram865_left.bind (run row27686Orientation.signs 32 0x409884a798b6967587a395a375a390a380a397839753954387a280a2a382a3729562873282615341a03140318621762192a0a94098402130321086b996b884a743a721a798b661a587a382a380a3a27352738173a37287a1967153718261a0314031a621862176219840974091402130321084a743a721a761a587a375a382a380a3a273827381738073975395439143a37270325371a0314031a62195402130321043a721a761a5957487a375a3a273a653a3726352537150415031403197402130321043a721a775a3a2735273a3726372a072a3715371703121303210))).map Grid.toRows)
private def box27686_6_gram866_run0 : Option (Grid 12) := box27686_6_gram866_run0Rows.map Grid.ofRows
private theorem box27686_6_gram866_run0_eq : (box27686_6_gram865_left.bind (run row27686Orientation.signs 32 0x409884a798b6967587a395a375a390a380a397839753954387a280a2a382a3729562873282615341a03140318621762192a0a94098402130321086b996b884a743a721a798b661a587a382a380a3a27352738173a37287a1967153718261a0314031a621862176219840974091402130321084a743a721a761a587a375a382a380a3a273827381738073975395439143a37270325371a0314031a62195402130321043a721a761a5957487a375a3a273a653a3726352537150415031403197402130321043a721a775a3a2735273a3726372a072a3715371703121303210)) = box27686_6_gram866_run0 := by decide +kernel

private def box27686_6_gram866_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram866_run0.bind (run row27686Orientation.signs 32 0x409884a798b6967587a395a375a390a380a397839753954387a280a2a382a3729562873282615341a03140318621762192a0a94098402130321086b996b884a743a721a798b661a587a382a380a3a27352738173a37287a1967153718261a0314031a621862176219840974091402130321084a743a721a761a587a375a382a380a3a273827381738073975395439143a37270325371a0314031a6219540))).map Grid.toRows)
private def box27686_6_gram866_run32 : Option (Grid 12) := box27686_6_gram866_run32Rows.map Grid.ofRows
private theorem box27686_6_gram866_run32_eq : (box27686_6_gram866_run0.bind (run row27686Orientation.signs 32 0x409884a798b6967587a395a375a390a380a397839753954387a280a2a382a3729562873282615341a03140318621762192a0a94098402130321086b996b884a743a721a798b661a587a382a380a3a27352738173a37287a1967153718261a0314031a621862176219840974091402130321084a743a721a761a587a375a382a380a3a273827381738073975395439143a37270325371a0314031a6219540)) = box27686_6_gram866_run32 := by decide +kernel

private def box27686_6_gram866_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram866_run32.bind (run row27686Orientation.signs 32 0x409884a798b6967587a395a375a390a380a397839753954387a280a2a382a3729562873282615341a03140318621762192a0a94098402130321086b996b884a743a721a798b661a587a382a380a3a27352738173a37287a1967153718261))).map Grid.toRows)
private def box27686_6_gram866_run64 : Option (Grid 12) := box27686_6_gram866_run64Rows.map Grid.ofRows
private theorem box27686_6_gram866_run64_eq : (box27686_6_gram866_run32.bind (run row27686Orientation.signs 32 0x409884a798b6967587a395a375a390a380a397839753954387a280a2a382a3729562873282615341a03140318621762192a0a94098402130321086b996b884a743a721a798b661a587a382a380a3a27352738173a37287a1967153718261)) = box27686_6_gram866_run64 := by decide +kernel

private def box27686_6_gram866_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram866_run64.bind (run row27686Orientation.signs 15 0x409884a798b6967587a395a375a390a380a397839753954387a280a2a382))).map Grid.toRows)
private def box27686_6_gram866_run96 : Option (Grid 12) := box27686_6_gram866_run96Rows.map Grid.ofRows
private theorem box27686_6_gram866_run96_eq : (box27686_6_gram866_run64.bind (run row27686Orientation.signs 15 0x409884a798b6967587a395a375a390a380a397839753954387a280a2a382)) = box27686_6_gram866_run96 := by decide +kernel

private theorem box27686_6_gram866_run : box27686_6_gram865_left.bind (run row27686Orientation.signs 111 0x409884a798b6967587a395a375a390a380a397839753954387a280a2a382a3729562873282615341a03140318621762192a0a94098402130321086b996b884a743a721a798b661a587a382a380a3a27352738173a37287a1967153718261a0314031a621862176219840974091402130321084a743a721a761a587a375a382a380a3a273827381738073975395439143a37270325371a0314031a62195402130321043a721a761a5957487a375a3a273a653a3726352537150415031403197402130321043a721a775a3a2735273a3726372a072a3715371703121303210) = box27686_6_gram866_run96 :=
  run_from_eq row27686Orientation.signs 32 79 0x409884a798b6967587a395a375a390a380a397839753954387a280a2a382a3729562873282615341a03140318621762192a0a94098402130321086b996b884a743a721a798b661a587a382a380a3a27352738173a37287a1967153718261a0314031a621862176219840974091402130321084a743a721a761a587a375a382a380a3a273827381738073975395439143a37270325371a0314031a62195402130321043a721a761a5957487a375a3a273a653a3726352537150415031403197402130321043a721a775a3a2735273a3726372a072a3715371703121303210 box27686_6_gram866_run0_eq (run_from_eq row27686Orientation.signs 32 47 0x409884a798b6967587a395a375a390a380a397839753954387a280a2a382a3729562873282615341a03140318621762192a0a94098402130321086b996b884a743a721a798b661a587a382a380a3a27352738173a37287a1967153718261a0314031a621862176219840974091402130321084a743a721a761a587a375a382a380a3a273827381738073975395439143a37270325371a0314031a6219540 box27686_6_gram866_run32_eq (run_from_eq row27686Orientation.signs 32 15 0x409884a798b6967587a395a375a390a380a397839753954387a280a2a382a3729562873282615341a03140318621762192a0a94098402130321086b996b884a743a721a798b661a587a382a380a3a27352738173a37287a1967153718261 box27686_6_gram866_run64_eq (box27686_6_gram866_run96_eq)))

def box27686_6_gram866 : Tree 12 := .close 111 0x409884a798b6967587a395a375a390a380a397839753954387a280a2a382a3729562873282615341a03140318621762192a0a94098402130321086b996b884a743a721a798b661a587a382a380a3a27352738173a37287a1967153718261a0314031a621862176219840974091402130321084a743a721a761a587a375a382a380a3a273827381738073975395439143a37270325371a0314031a62195402130321043a721a761a5957487a375a3a273a653a3726352537150415031403197402130321043a721a775a3a2735273a3726372a072a3715371703121303210
private theorem box27686_6_gram866_checked : box27686_6_gram866.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram865_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram866_run (by decide +kernel)

private def box27686_6_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram865_right.bind (run row27686Orientation.signs 12 0x312032a721a7a273a3212130321032a721a7a273a372a371))).map Grid.toRows)
private def box27686_6_gram867_run0 : Option (Grid 12) := box27686_6_gram867_run0Rows.map Grid.ofRows
private theorem box27686_6_gram867_run0_eq : (box27686_6_gram865_right.bind (run row27686Orientation.signs 12 0x312032a721a7a273a3212130321032a721a7a273a372a371)) = box27686_6_gram867_run0 := by decide +kernel

private theorem box27686_6_gram867_run : box27686_6_gram865_right.bind (run row27686Orientation.signs 12 0x312032a721a7a273a3212130321032a721a7a273a372a371) = box27686_6_gram867_run0 :=
  box27686_6_gram867_run0_eq

def box27686_6_gram867 : Tree 12 := .close 12 0x312032a721a7a273a3212130321032a721a7a273a372a371
private theorem box27686_6_gram867_checked : box27686_6_gram867.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram865_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram867_run (by decide +kernel)

def box27686_6_gram865 : Tree 12 := .split 57 0x21a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a2732130321021a7a273a3722130321021a7a273a3722130321021a7a2732130321021a7a27392302130321082a721a7a974a27387a175a154a1a471a371 3 7 (72239506832321) box27686_6_gram866 box27686_6_gram867
private theorem box27686_6_gram865_checked : box27686_6_gram865.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram855_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram865_run box27686_6_gram865_left_eq box27686_6_gram865_right_eq box27686_6_gram866_checked box27686_6_gram867_checked

def box27686_6_gram855 : Tree 12 := .split 5 0x21303210217332102173 1 10 (134486167441727) box27686_6_gram856 box27686_6_gram865
theorem box27686_6_gram855_checked : box27686_6_gram855.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram831_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram855_run box27686_6_gram855_left_eq box27686_6_gram855_right_eq box27686_6_gram856_checked box27686_6_gram865_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
