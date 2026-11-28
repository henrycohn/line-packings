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
private def box27686_7_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram880_left.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
private def box27686_7_gram881_run0 : Option (Grid 12) := box27686_7_gram881_run0Rows.map Grid.ofRows
private theorem box27686_7_gram881_run0_eq : (box27686_7_gram880_left.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_7_gram881_run0 := by decide +kernel

private theorem box27686_7_gram881_run : box27686_7_gram880_left.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_7_gram881_run0 :=
  box27686_7_gram881_run0_eq

private def box27686_7_gram881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram881_run0 0 0 3 7 (72573870776630) false).map Grid.toRows)
private def box27686_7_gram881_left : Option (Grid 12) := box27686_7_gram881_leftRows.map Grid.ofRows
private theorem box27686_7_gram881_left_eq : splitChild? row27686Orientation.signs box27686_7_gram881_run0 0 0 3 7 (72573870776630) false = box27686_7_gram881_left := by decide +kernel

private def box27686_7_gram881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram881_run0 0 0 3 7 (72573870776630) true).map Grid.toRows)
private def box27686_7_gram881_right : Option (Grid 12) := box27686_7_gram881_rightRows.map Grid.ofRows
private theorem box27686_7_gram881_right_eq : splitChild? row27686Orientation.signs box27686_7_gram881_run0 0 0 3 7 (72573870776630) true = box27686_7_gram881_right := by decide +kernel

private theorem box27686_7_gram882_run : box27686_7_gram881_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram881_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram881_left

private def box27686_7_gram882_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram881_left 0 0 1 7 (-52597472599889) false).map Grid.toRows)
private def box27686_7_gram882_left : Option (Grid 12) := box27686_7_gram882_leftRows.map Grid.ofRows
private theorem box27686_7_gram882_left_eq : splitChild? row27686Orientation.signs box27686_7_gram881_left 0 0 1 7 (-52597472599889) false = box27686_7_gram882_left := by decide +kernel

private def box27686_7_gram882_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram881_left 0 0 1 7 (-52597472599889) true).map Grid.toRows)
private def box27686_7_gram882_right : Option (Grid 12) := box27686_7_gram882_rightRows.map Grid.ofRows
private theorem box27686_7_gram882_right_eq : splitChild? row27686Orientation.signs box27686_7_gram881_left 0 0 1 7 (-52597472599889) true = box27686_7_gram882_right := by decide +kernel

private def box27686_7_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram882_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b781874184909840b398b19884a7b184917481939783b183807387a1a4818471874190319840b398b794819391738073847187419031984084a791749783807387a181938741984084938193807398438471874198a084a0a94091408493a983527380739871537197314031327087a3a0739143a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_7_gram883_run0 : Option (Grid 12) := box27686_7_gram883_run0Rows.map Grid.ofRows
private theorem box27686_7_gram883_run0_eq : (box27686_7_gram882_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b781874184909840b398b19884a7b184917481939783b183807387a1a4818471874190319840b398b794819391738073847187419031984084a791749783807387a181938741984084938193807398438471874198a084a0a94091408493a983527380739871537197314031327087a3a0739143a07275a1a471a37143717031)) = box27686_7_gram883_run0 := by decide +kernel

private def box27686_7_gram883_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram883_run0.bind (run row27686Orientation.signs 32 0x52b6b573b273b781874184909840b398b19884a7b184917481939783b183807387a1a4818471874190319840b398b794819391738073847187419031984084a7917497838073))).map Grid.toRows)
private def box27686_7_gram883_run32 : Option (Grid 12) := box27686_7_gram883_run32Rows.map Grid.ofRows
private theorem box27686_7_gram883_run32_eq : (box27686_7_gram883_run0.bind (run row27686Orientation.signs 32 0x52b6b573b273b781874184909840b398b19884a7b184917481939783b183807387a1a4818471874190319840b398b794819391738073847187419031984084a7917497838073)) = box27686_7_gram883_run32 := by decide +kernel

private def box27686_7_gram883_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram883_run32.bind (run row27686Orientation.signs 3 0x52b6b573b273))).map Grid.toRows)
private def box27686_7_gram883_run64 : Option (Grid 12) := box27686_7_gram883_run64Rows.map Grid.ofRows
private theorem box27686_7_gram883_run64_eq : (box27686_7_gram883_run32.bind (run row27686Orientation.signs 3 0x52b6b573b273)) = box27686_7_gram883_run64 := by decide +kernel

private theorem box27686_7_gram883_run : box27686_7_gram882_left.bind (run row27686Orientation.signs 67 0x52b6b573b273b781874184909840b398b19884a7b184917481939783b183807387a1a4818471874190319840b398b794819391738073847187419031984084a791749783807387a181938741984084938193807398438471874198a084a0a94091408493a983527380739871537197314031327087a3a0739143a07275a1a471a37143717031) = box27686_7_gram883_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x52b6b573b273b781874184909840b398b19884a7b184917481939783b183807387a1a4818471874190319840b398b794819391738073847187419031984084a791749783807387a181938741984084938193807398438471874198a084a0a94091408493a983527380739871537197314031327087a3a0739143a07275a1a471a37143717031 box27686_7_gram883_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x52b6b573b273b781874184909840b398b19884a7b184917481939783b183807387a1a4818471874190319840b398b794819391738073847187419031984084a7917497838073 box27686_7_gram883_run32_eq (box27686_7_gram883_run64_eq))

def box27686_7_gram883 : Tree 12 := .close 67 0x52b6b573b273b781874184909840b398b19884a7b184917481939783b183807387a1a4818471874190319840b398b794819391738073847187419031984084a791749783807387a181938741984084938193807398438471874198a084a0a94091408493a983527380739871537197314031327087a3a0739143a07275a1a471a37143717031
private theorem box27686_7_gram883_checked : box27686_7_gram883.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram882_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram883_run (by decide +kernel)

private def box27686_7_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram882_right.bind (run row27686Orientation.signs 26 0x81939840534184a09140632084932173807398715471537197314031327087a3a0739143a072607287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_7_gram884_run0 : Option (Grid 12) := box27686_7_gram884_run0Rows.map Grid.ofRows
private theorem box27686_7_gram884_run0_eq : (box27686_7_gram882_right.bind (run row27686Orientation.signs 26 0x81939840534184a09140632084932173807398715471537197314031327087a3a0739143a072607287a175a1a471a37143717031)) = box27686_7_gram884_run0 := by decide +kernel

private theorem box27686_7_gram884_run : box27686_7_gram882_right.bind (run row27686Orientation.signs 26 0x81939840534184a09140632084932173807398715471537197314031327087a3a0739143a072607287a175a1a471a37143717031) = box27686_7_gram884_run0 :=
  box27686_7_gram884_run0_eq

private def box27686_7_gram884_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram884_run0 0 0 1 10 (123059697599744) false).map Grid.toRows)
private def box27686_7_gram884_left : Option (Grid 12) := box27686_7_gram884_leftRows.map Grid.ofRows
private theorem box27686_7_gram884_left_eq : splitChild? row27686Orientation.signs box27686_7_gram884_run0 0 0 1 10 (123059697599744) false = box27686_7_gram884_left := by decide +kernel

private def box27686_7_gram884_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram884_run0 0 0 1 10 (123059697599744) true).map Grid.toRows)
private def box27686_7_gram884_right : Option (Grid 12) := box27686_7_gram884_rightRows.map Grid.ofRows
private theorem box27686_7_gram884_right_eq : splitChild? row27686Orientation.signs box27686_7_gram884_run0 0 0 1 10 (123059697599744) true = box27686_7_gram884_right := by decide +kernel

private def box27686_7_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram884_left.bind (run row27686Orientation.signs 32 0x7641762164906480961086b961a960a996b864a561a5a6859174978385732173807387a196718571a05190315031a62186213270a940984061a59174819397838273a0738073a6537653635287a1847153717051984087a38193a983a273527380735073984387a175a184a1a471a371))).map Grid.toRows)
private def box27686_7_gram885_run0 : Option (Grid 12) := box27686_7_gram885_run0Rows.map Grid.ofRows
private theorem box27686_7_gram885_run0_eq : (box27686_7_gram884_left.bind (run row27686Orientation.signs 32 0x7641762164906480961086b961a960a996b864a561a5a6859174978385732173807387a196718571a05190315031a62186213270a940984061a59174819397838273a0738073a6537653635287a1847153717051984087a38193a983a273527380735073984387a175a184a1a471a371)) = box27686_7_gram885_run0 := by decide +kernel

private def box27686_7_gram885_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram885_run0.bind (run row27686Orientation.signs 24 0x7641762164906480961086b961a960a996b864a561a5a6859174978385732173807387a196718571a05190315031a621))).map Grid.toRows)
private def box27686_7_gram885_run32 : Option (Grid 12) := box27686_7_gram885_run32Rows.map Grid.ofRows
private theorem box27686_7_gram885_run32_eq : (box27686_7_gram885_run0.bind (run row27686Orientation.signs 24 0x7641762164906480961086b961a960a996b864a561a5a6859174978385732173807387a196718571a05190315031a621)) = box27686_7_gram885_run32 := by decide +kernel

private theorem box27686_7_gram885_run : box27686_7_gram884_left.bind (run row27686Orientation.signs 56 0x7641762164906480961086b961a960a996b864a561a5a6859174978385732173807387a196718571a05190315031a62186213270a940984061a59174819397838273a0738073a6537653635287a1847153717051984087a38193a983a273527380735073984387a175a184a1a471a371) = box27686_7_gram885_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x7641762164906480961086b961a960a996b864a561a5a6859174978385732173807387a196718571a05190315031a62186213270a940984061a59174819397838273a0738073a6537653635287a1847153717051984087a38193a983a273527380735073984387a175a184a1a471a371 box27686_7_gram885_run0_eq (box27686_7_gram885_run32_eq)

def box27686_7_gram885 : Tree 12 := .close 56 0x7641762164906480961086b961a960a996b864a561a5a6859174978385732173807387a196718571a05190315031a62186213270a940984061a59174819397838273a0738073a6537653635287a1847153717051984087a38193a983a273527380735073984387a175a184a1a471a371
private theorem box27686_7_gram885_checked : box27686_7_gram885.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram884_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram885_run (by decide +kernel)

private def box27686_7_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram884_right.bind (run row27686Orientation.signs 32 0x769196719761762196b861a598a3a6218621a940984061a5827381732173a6539143904376a263528471537184a032a043a787a3a983a2735273a07387a175a1a471a371))).map Grid.toRows)
private def box27686_7_gram886_run0 : Option (Grid 12) := box27686_7_gram886_run0Rows.map Grid.ofRows
private theorem box27686_7_gram886_run0_eq : (box27686_7_gram884_right.bind (run row27686Orientation.signs 32 0x769196719761762196b861a598a3a6218621a940984061a5827381732173a6539143904376a263528471537184a032a043a787a3a983a2735273a07387a175a1a471a371)) = box27686_7_gram886_run0 := by decide +kernel

private def box27686_7_gram886_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram886_run0.bind (run row27686Orientation.signs 2 0x76919671))).map Grid.toRows)
private def box27686_7_gram886_run32 : Option (Grid 12) := box27686_7_gram886_run32Rows.map Grid.ofRows
private theorem box27686_7_gram886_run32_eq : (box27686_7_gram886_run0.bind (run row27686Orientation.signs 2 0x76919671)) = box27686_7_gram886_run32 := by decide +kernel

private theorem box27686_7_gram886_run : box27686_7_gram884_right.bind (run row27686Orientation.signs 34 0x769196719761762196b861a598a3a6218621a940984061a5827381732173a6539143904376a263528471537184a032a043a787a3a983a2735273a07387a175a1a471a371) = box27686_7_gram886_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x769196719761762196b861a598a3a6218621a940984061a5827381732173a6539143904376a263528471537184a032a043a787a3a983a2735273a07387a175a1a471a371 box27686_7_gram886_run0_eq (box27686_7_gram886_run32_eq)

def box27686_7_gram886 : Tree 12 := .close 34 0x769196719761762196b861a598a3a6218621a940984061a5827381732173a6539143904376a263528471537184a032a043a787a3a983a2735273a07387a175a1a471a371
private theorem box27686_7_gram886_checked : box27686_7_gram886.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram884_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram886_run (by decide +kernel)

def box27686_7_gram884 : Tree 12 := .split 26 0x81939840534184a09140632084932173807398715471537197314031327087a3a0739143a072607287a175a1a471a37143717031 1 10 (123059697599744) box27686_7_gram885 box27686_7_gram886
private theorem box27686_7_gram884_checked : box27686_7_gram884.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram882_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram884_run box27686_7_gram884_left_eq box27686_7_gram884_right_eq box27686_7_gram885_checked box27686_7_gram886_checked

def box27686_7_gram882 : Tree 12 := .split 0 0x0 1 7 (-52597472599889) box27686_7_gram883 box27686_7_gram884
private theorem box27686_7_gram882_checked : box27686_7_gram882.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram881_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram882_run box27686_7_gram882_left_eq box27686_7_gram882_right_eq box27686_7_gram883_checked box27686_7_gram884_checked

private def box27686_7_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram881_right.bind (run row27686Orientation.signs 3 0x403192304371))).map Grid.toRows)
private def box27686_7_gram887_run0 : Option (Grid 12) := box27686_7_gram887_run0Rows.map Grid.ofRows
private theorem box27686_7_gram887_run0_eq : (box27686_7_gram881_right.bind (run row27686Orientation.signs 3 0x403192304371)) = box27686_7_gram887_run0 := by decide +kernel

private theorem box27686_7_gram887_run : box27686_7_gram881_right.bind (run row27686Orientation.signs 3 0x403192304371) = box27686_7_gram887_run0 :=
  box27686_7_gram887_run0_eq

private def box27686_7_gram887_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram887_run0 0 0 1 7 (-52597472599889) false).map Grid.toRows)
private def box27686_7_gram887_left : Option (Grid 12) := box27686_7_gram887_leftRows.map Grid.ofRows
private theorem box27686_7_gram887_left_eq : splitChild? row27686Orientation.signs box27686_7_gram887_run0 0 0 1 7 (-52597472599889) false = box27686_7_gram887_left := by decide +kernel

private def box27686_7_gram887_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram887_run0 0 0 1 7 (-52597472599889) true).map Grid.toRows)
private def box27686_7_gram887_right : Option (Grid 12) := box27686_7_gram887_rightRows.map Grid.ofRows
private theorem box27686_7_gram887_right_eq : splitChild? row27686Orientation.signs box27686_7_gram887_run0 0 0 1 7 (-52597472599889) true = box27686_7_gram887_right := by decide +kernel

private def box27686_7_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram887_left.bind (run row27686Orientation.signs 32 0xb562b281b571b19882a752b6b265b184917481939783b573b2738273917387a1b781874184909840b398b19884a7b1849174b79381939783b1839173807387a1874190319840b3989174819397839173807387a184718741984084a7917481939783807387a18741984084938193984398a084a0a940849352732173807340313270984084a787a3a07380739143a07275a1a4718471a37143717031))).map Grid.toRows)
private def box27686_7_gram888_run0 : Option (Grid 12) := box27686_7_gram888_run0Rows.map Grid.ofRows
private theorem box27686_7_gram888_run0_eq : (box27686_7_gram887_left.bind (run row27686Orientation.signs 32 0xb562b281b571b19882a752b6b265b184917481939783b573b2738273917387a1b781874184909840b398b19884a7b1849174b79381939783b1839173807387a1874190319840b3989174819397839173807387a184718741984084a7917481939783807387a18741984084938193984398a084a0a940849352732173807340313270984084a787a3a07380739143a07275a1a4718471a37143717031)) = box27686_7_gram888_run0 := by decide +kernel

private def box27686_7_gram888_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram888_run0.bind (run row27686Orientation.signs 32 0xb562b281b571b19882a752b6b265b184917481939783b573b2738273917387a1b781874184909840b398b19884a7b1849174b79381939783b1839173807387a1874190319840b3989174819397839173807387a184718741984084a7))).map Grid.toRows)
private def box27686_7_gram888_run32 : Option (Grid 12) := box27686_7_gram888_run32Rows.map Grid.ofRows
private theorem box27686_7_gram888_run32_eq : (box27686_7_gram888_run0.bind (run row27686Orientation.signs 32 0xb562b281b571b19882a752b6b265b184917481939783b573b2738273917387a1b781874184909840b398b19884a7b1849174b79381939783b1839173807387a1874190319840b3989174819397839173807387a184718741984084a7)) = box27686_7_gram888_run32 := by decide +kernel

private def box27686_7_gram888_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram888_run32.bind (run row27686Orientation.signs 14 0xb562b281b571b19882a752b6b265b184917481939783b573b2738273))).map Grid.toRows)
private def box27686_7_gram888_run64 : Option (Grid 12) := box27686_7_gram888_run64Rows.map Grid.ofRows
private theorem box27686_7_gram888_run64_eq : (box27686_7_gram888_run32.bind (run row27686Orientation.signs 14 0xb562b281b571b19882a752b6b265b184917481939783b573b2738273)) = box27686_7_gram888_run64 := by decide +kernel

private theorem box27686_7_gram888_run : box27686_7_gram887_left.bind (run row27686Orientation.signs 78 0xb562b281b571b19882a752b6b265b184917481939783b573b2738273917387a1b781874184909840b398b19884a7b1849174b79381939783b1839173807387a1874190319840b3989174819397839173807387a184718741984084a7917481939783807387a18741984084938193984398a084a0a940849352732173807340313270984084a787a3a07380739143a07275a1a4718471a37143717031) = box27686_7_gram888_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0xb562b281b571b19882a752b6b265b184917481939783b573b2738273917387a1b781874184909840b398b19884a7b1849174b79381939783b1839173807387a1874190319840b3989174819397839173807387a184718741984084a7917481939783807387a18741984084938193984398a084a0a940849352732173807340313270984084a787a3a07380739143a07275a1a4718471a37143717031 box27686_7_gram888_run0_eq (run_from_eq row27686Orientation.signs 32 14 0xb562b281b571b19882a752b6b265b184917481939783b573b2738273917387a1b781874184909840b398b19884a7b1849174b79381939783b1839173807387a1874190319840b3989174819397839173807387a184718741984084a7 box27686_7_gram888_run32_eq (box27686_7_gram888_run64_eq))

def box27686_7_gram888 : Tree 12 := .close 78 0xb562b281b571b19882a752b6b265b184917481939783b573b2738273917387a1b781874184909840b398b19884a7b1849174b79381939783b1839173807387a1874190319840b3989174819397839173807387a184718741984084a7917481939783807387a18741984084938193984398a084a0a940849352732173807340313270984084a787a3a07380739143a07275a1a4718471a37143717031
private theorem box27686_7_gram888_checked : box27686_7_gram888.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram887_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram888_run (by decide +kernel)

private def box27686_7_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram887_right.bind (run row27686Orientation.signs 29 0xb3989840847187a181939840807387a18493819398a084a0a940a9838073914340313270984084a787a380a3a073a07287a1a471a37143717031))).map Grid.toRows)
private def box27686_7_gram889_run0 : Option (Grid 12) := box27686_7_gram889_run0Rows.map Grid.ofRows
private theorem box27686_7_gram889_run0_eq : (box27686_7_gram887_right.bind (run row27686Orientation.signs 29 0xb3989840847187a181939840807387a18493819398a084a0a940a9838073914340313270984084a787a380a3a073a07287a1a471a37143717031)) = box27686_7_gram889_run0 := by decide +kernel

private theorem box27686_7_gram889_run : box27686_7_gram887_right.bind (run row27686Orientation.signs 29 0xb3989840847187a181939840807387a18493819398a084a0a940a9838073914340313270984084a787a380a3a073a07287a1a471a37143717031) = box27686_7_gram889_run0 :=
  box27686_7_gram889_run0_eq

private def box27686_7_gram889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram889_run0 0 0 1 10 (123059697599744) false).map Grid.toRows)
private def box27686_7_gram889_left : Option (Grid 12) := box27686_7_gram889_leftRows.map Grid.ofRows
private theorem box27686_7_gram889_left_eq : splitChild? row27686Orientation.signs box27686_7_gram889_run0 0 0 1 10 (123059697599744) false = box27686_7_gram889_left := by decide +kernel

private def box27686_7_gram889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram889_run0 0 0 1 10 (123059697599744) true).map Grid.toRows)
private def box27686_7_gram889_right : Option (Grid 12) := box27686_7_gram889_rightRows.map Grid.ofRows
private theorem box27686_7_gram889_right_eq : splitChild? row27686Orientation.signs box27686_7_gram889_run0 0 0 1 10 (123059697599744) true = box27686_7_gram889_right := by decide +kernel

private def box27686_7_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram889_left.bind (run row27686Orientation.signs 32 0x52b6b273b792b78192a0a980b398b597b2a39783807387a1b7819571a051874190315031b7909840b398b098b1848493b19381935273917350738471537197319031984043a791749783b083a273807387a175a184a1a471a371))).map Grid.toRows)
private def box27686_7_gram890_run0 : Option (Grid 12) := box27686_7_gram890_run0Rows.map Grid.ofRows
private theorem box27686_7_gram890_run0_eq : (box27686_7_gram889_left.bind (run row27686Orientation.signs 32 0x52b6b273b792b78192a0a980b398b597b2a39783807387a1b7819571a051874190315031b7909840b398b098b1848493b19381935273917350738471537197319031984043a791749783b083a273807387a175a184a1a471a371)) = box27686_7_gram890_run0 := by decide +kernel

private def box27686_7_gram890_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram890_run0.bind (run row27686Orientation.signs 13 0x52b6b273b792b78192a0a980b398b597b2a39783807387a1b781))).map Grid.toRows)
private def box27686_7_gram890_run32 : Option (Grid 12) := box27686_7_gram890_run32Rows.map Grid.ofRows
private theorem box27686_7_gram890_run32_eq : (box27686_7_gram890_run0.bind (run row27686Orientation.signs 13 0x52b6b273b792b78192a0a980b398b597b2a39783807387a1b781)) = box27686_7_gram890_run32 := by decide +kernel

private theorem box27686_7_gram890_run : box27686_7_gram889_left.bind (run row27686Orientation.signs 45 0x52b6b273b792b78192a0a980b398b597b2a39783807387a1b7819571a051874190315031b7909840b398b098b1848493b19381935273917350738471537197319031984043a791749783b083a273807387a175a184a1a471a371) = box27686_7_gram890_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x52b6b273b792b78192a0a980b398b597b2a39783807387a1b7819571a051874190315031b7909840b398b098b1848493b19381935273917350738471537197319031984043a791749783b083a273807387a175a184a1a471a371 box27686_7_gram890_run0_eq (box27686_7_gram890_run32_eq)

def box27686_7_gram890 : Tree 12 := .close 45 0x52b6b273b792b78192a0a980b398b597b2a39783807387a1b7819571a051874190315031b7909840b398b098b1848493b19381935273917350738471537197319031984043a791749783b083a273807387a175a184a1a471a371
private theorem box27686_7_gram890_checked : box27686_7_gram890.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram889_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram890_run (by decide +kernel)

private def box27686_7_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram889_right.bind (run row27686Orientation.signs 32 0x96b898b69675867596718621762121a761a5a27382732173a6537692635292a032a098406372957185718471978380737692967287a1a0519731503192a081935273507395439143904395715471537143a7a9839783a273a07375a1a471a371))).map Grid.toRows)
private def box27686_7_gram891_run0 : Option (Grid 12) := box27686_7_gram891_run0Rows.map Grid.ofRows
private theorem box27686_7_gram891_run0_eq : (box27686_7_gram889_right.bind (run row27686Orientation.signs 32 0x96b898b69675867596718621762121a761a5a27382732173a6537692635292a032a098406372957185718471978380737692967287a1a0519731503192a081935273507395439143904395715471537143a7a9839783a273a07375a1a471a371)) = box27686_7_gram891_run0 := by decide +kernel

private def box27686_7_gram891_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram891_run0.bind (run row27686Orientation.signs 16 0x96b898b69675867596718621762121a761a5a27382732173a6537692635292a0))).map Grid.toRows)
private def box27686_7_gram891_run32 : Option (Grid 12) := box27686_7_gram891_run32Rows.map Grid.ofRows
private theorem box27686_7_gram891_run32_eq : (box27686_7_gram891_run0.bind (run row27686Orientation.signs 16 0x96b898b69675867596718621762121a761a5a27382732173a6537692635292a0)) = box27686_7_gram891_run32 := by decide +kernel

private theorem box27686_7_gram891_run : box27686_7_gram889_right.bind (run row27686Orientation.signs 48 0x96b898b69675867596718621762121a761a5a27382732173a6537692635292a032a098406372957185718471978380737692967287a1a0519731503192a081935273507395439143904395715471537143a7a9839783a273a07375a1a471a371) = box27686_7_gram891_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x96b898b69675867596718621762121a761a5a27382732173a6537692635292a032a098406372957185718471978380737692967287a1a0519731503192a081935273507395439143904395715471537143a7a9839783a273a07375a1a471a371 box27686_7_gram891_run0_eq (box27686_7_gram891_run32_eq)

def box27686_7_gram891 : Tree 12 := .close 48 0x96b898b69675867596718621762121a761a5a27382732173a6537692635292a032a098406372957185718471978380737692967287a1a0519731503192a081935273507395439143904395715471537143a7a9839783a273a07375a1a471a371
private theorem box27686_7_gram891_checked : box27686_7_gram891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram889_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram891_run (by decide +kernel)

def box27686_7_gram889 : Tree 12 := .split 29 0xb3989840847187a181939840807387a18493819398a084a0a940a9838073914340313270984084a787a380a3a073a07287a1a471a37143717031 1 10 (123059697599744) box27686_7_gram890 box27686_7_gram891
private theorem box27686_7_gram889_checked : box27686_7_gram889.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram887_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram889_run box27686_7_gram889_left_eq box27686_7_gram889_right_eq box27686_7_gram890_checked box27686_7_gram891_checked

def box27686_7_gram887 : Tree 12 := .split 3 0x403192304371 1 7 (-52597472599889) box27686_7_gram888 box27686_7_gram889
private theorem box27686_7_gram887_checked : box27686_7_gram887.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram881_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram887_run box27686_7_gram887_left_eq box27686_7_gram887_right_eq box27686_7_gram888_checked box27686_7_gram889_checked

def box27686_7_gram881 : Tree 12 := .split 3 0x43a7a471a371 3 7 (72573870776630) box27686_7_gram882 box27686_7_gram887
theorem box27686_7_gram881_checked : box27686_7_gram881.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram880_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram881_run box27686_7_gram881_left_eq box27686_7_gram881_right_eq box27686_7_gram882_checked box27686_7_gram887_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
