module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram1492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1491_left.bind (run row27686Orientation.signs 3 0x923043a7a371))).map Grid.toRows)
private def box27686_19_gram1492_run0 : Option (Grid 12) := box27686_19_gram1492_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1492_run0_eq : (box27686_19_gram1491_left.bind (run row27686Orientation.signs 3 0x923043a7a371)) = box27686_19_gram1492_run0 := by decide +kernel

private theorem box27686_19_gram1492_run : box27686_19_gram1491_left.bind (run row27686Orientation.signs 3 0x923043a7a371) = box27686_19_gram1492_run0 :=
  box27686_19_gram1492_run0_eq

private def box27686_19_gram1492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1492_run0 0 0 1 7 (-58290243255845) false).map Grid.toRows)
private def box27686_19_gram1492_left : Option (Grid 12) := box27686_19_gram1492_leftRows.map Grid.ofRows
private theorem box27686_19_gram1492_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1492_run0 0 0 1 7 (-58290243255845) false = box27686_19_gram1492_left := by decide +kernel

private def box27686_19_gram1492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1492_run0 0 0 1 7 (-58290243255845) true).map Grid.toRows)
private def box27686_19_gram1492_right : Option (Grid 12) := box27686_19_gram1492_rightRows.map Grid.ofRows
private theorem box27686_19_gram1492_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1492_run0 0 0 1 7 (-58290243255845) true = box27686_19_gram1492_right := by decide +kernel

private def box27686_19_gram1493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1492_left.bind (run row27686Orientation.signs 16 0x8493984084a0217380734031327084a787a3a0739143a072a471a37143717031))).map Grid.toRows)
private def box27686_19_gram1493_run0 : Option (Grid 12) := box27686_19_gram1493_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1493_run0_eq : (box27686_19_gram1492_left.bind (run row27686Orientation.signs 16 0x8493984084a0217380734031327084a787a3a0739143a072a471a37143717031)) = box27686_19_gram1493_run0 := by decide +kernel

private theorem box27686_19_gram1493_run : box27686_19_gram1492_left.bind (run row27686Orientation.signs 16 0x8493984084a0217380734031327084a787a3a0739143a072a471a37143717031) = box27686_19_gram1493_run0 :=
  box27686_19_gram1493_run0_eq

private def box27686_19_gram1493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1493_run0 0 0 1 10 (127148088925996) false).map Grid.toRows)
private def box27686_19_gram1493_left : Option (Grid 12) := box27686_19_gram1493_leftRows.map Grid.ofRows
private theorem box27686_19_gram1493_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1493_run0 0 0 1 10 (127148088925996) false = box27686_19_gram1493_left := by decide +kernel

private def box27686_19_gram1493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1493_run0 0 0 1 10 (127148088925996) true).map Grid.toRows)
private def box27686_19_gram1493_right : Option (Grid 12) := box27686_19_gram1493_rightRows.map Grid.ofRows
private theorem box27686_19_gram1493_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1493_run0 0 0 1 10 (127148088925996) true = box27686_19_gram1493_right := by decide +kernel

private def box27686_19_gram1494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1493_left.bind (run row27686Orientation.signs 32 0xb562b281b571b19882a752b6b265b184917481939783b573b2738273917387a1b7818471874184909840b398b198b1849174b79381939783b1839173807387a18471874190319840b3989174819397839173807387a184a18741903198409174819397839173807387a18741917498a38193978387a184a18741a940984081939843847184938193a98352735371984084a787a380a3a07387a175a1a471a371))).map Grid.toRows)
private def box27686_19_gram1494_run0 : Option (Grid 12) := box27686_19_gram1494_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1494_run0_eq : (box27686_19_gram1493_left.bind (run row27686Orientation.signs 32 0xb562b281b571b19882a752b6b265b184917481939783b573b2738273917387a1b7818471874184909840b398b198b1849174b79381939783b1839173807387a18471874190319840b3989174819397839173807387a184a18741903198409174819397839173807387a18741917498a38193978387a184a18741a940984081939843847184938193a98352735371984084a787a380a3a07387a175a1a471a371)) = box27686_19_gram1494_run0 := by decide +kernel

private def box27686_19_gram1494_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1494_run0.bind (run row27686Orientation.signs 32 0xb562b281b571b19882a752b6b265b184917481939783b573b2738273917387a1b7818471874184909840b398b198b1849174b79381939783b1839173807387a18471874190319840b3989174819397839173807387a184a18741903198409174))).map Grid.toRows)
private def box27686_19_gram1494_run32 : Option (Grid 12) := box27686_19_gram1494_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1494_run32_eq : (box27686_19_gram1494_run0.bind (run row27686Orientation.signs 32 0xb562b281b571b19882a752b6b265b184917481939783b573b2738273917387a1b7818471874184909840b398b198b1849174b79381939783b1839173807387a18471874190319840b3989174819397839173807387a184a18741903198409174)) = box27686_19_gram1494_run32 := by decide +kernel

private def box27686_19_gram1494_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1494_run32.bind (run row27686Orientation.signs 16 0xb562b281b571b19882a752b6b265b184917481939783b573b2738273917387a1))).map Grid.toRows)
private def box27686_19_gram1494_run64 : Option (Grid 12) := box27686_19_gram1494_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1494_run64_eq : (box27686_19_gram1494_run32.bind (run row27686Orientation.signs 16 0xb562b281b571b19882a752b6b265b184917481939783b573b2738273917387a1)) = box27686_19_gram1494_run64 := by decide +kernel

private theorem box27686_19_gram1494_run : box27686_19_gram1493_left.bind (run row27686Orientation.signs 80 0xb562b281b571b19882a752b6b265b184917481939783b573b2738273917387a1b7818471874184909840b398b198b1849174b79381939783b1839173807387a18471874190319840b3989174819397839173807387a184a18741903198409174819397839173807387a18741917498a38193978387a184a18741a940984081939843847184938193a98352735371984084a787a380a3a07387a175a1a471a371) = box27686_19_gram1494_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0xb562b281b571b19882a752b6b265b184917481939783b573b2738273917387a1b7818471874184909840b398b198b1849174b79381939783b1839173807387a18471874190319840b3989174819397839173807387a184a18741903198409174819397839173807387a18741917498a38193978387a184a18741a940984081939843847184938193a98352735371984084a787a380a3a07387a175a1a471a371 box27686_19_gram1494_run0_eq (run_from_eq row27686Orientation.signs 32 16 0xb562b281b571b19882a752b6b265b184917481939783b573b2738273917387a1b7818471874184909840b398b198b1849174b79381939783b1839173807387a18471874190319840b3989174819397839173807387a184a18741903198409174 box27686_19_gram1494_run32_eq (box27686_19_gram1494_run64_eq))

def box27686_19_gram1494 : Tree 12 := .close 80 0xb562b281b571b19882a752b6b265b184917481939783b573b2738273917387a1b7818471874184909840b398b198b1849174b79381939783b1839173807387a18471874190319840b3989174819397839173807387a184a18741903198409174819397839173807387a18741917498a38193978387a184a18741a940984081939843847184938193a98352735371984084a787a380a3a07387a175a1a471a371
private theorem box27686_19_gram1494_checked : box27686_19_gram1494.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1493_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1494_run (by decide +kernel)

private def box27686_19_gram1495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1493_right.bind (run row27686Orientation.signs 28 0x847187a181939840807387a1847181939840847184a08493819380735073914376a24031984084a743a787a3a273a07387a175a1a471a371))).map Grid.toRows)
private def box27686_19_gram1495_run0 : Option (Grid 12) := box27686_19_gram1495_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1495_run0_eq : (box27686_19_gram1493_right.bind (run row27686Orientation.signs 28 0x847187a181939840807387a1847181939840847184a08493819380735073914376a24031984084a743a787a3a273a07387a175a1a471a371)) = box27686_19_gram1495_run0 := by decide +kernel

private theorem box27686_19_gram1495_run : box27686_19_gram1493_right.bind (run row27686Orientation.signs 28 0x847187a181939840807387a1847181939840847184a08493819380735073914376a24031984084a743a787a3a273a07387a175a1a471a371) = box27686_19_gram1495_run0 :=
  box27686_19_gram1495_run0_eq

private def box27686_19_gram1495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1495_run0 0 0 3 7 (70695996724500) false).map Grid.toRows)
private def box27686_19_gram1495_left : Option (Grid 12) := box27686_19_gram1495_leftRows.map Grid.ofRows
private theorem box27686_19_gram1495_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1495_run0 0 0 3 7 (70695996724500) false = box27686_19_gram1495_left := by decide +kernel

private def box27686_19_gram1495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1495_run0 0 0 3 7 (70695996724500) true).map Grid.toRows)
private def box27686_19_gram1495_right : Option (Grid 12) := box27686_19_gram1495_rightRows.map Grid.ofRows
private theorem box27686_19_gram1495_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1495_run0 0 0 3 7 (70695996724500) true = box27686_19_gram1495_right := by decide +kernel

private def box27686_19_gram1496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1495_left.bind (run row27686Orientation.signs 32 0x98b6967186217621984096b861a58193978382738073769287a184718741a621862192a09840974061a592a381939783a273827321738073a6539143904363523270a940984043a787a38493527390436372a072a3715371437170313270))).map Grid.toRows)
private def box27686_19_gram1496_run0 : Option (Grid 12) := box27686_19_gram1496_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1496_run0_eq : (box27686_19_gram1495_left.bind (run row27686Orientation.signs 32 0x98b6967186217621984096b861a58193978382738073769287a184718741a621862192a09840974061a592a381939783a273827321738073a6539143904363523270a940984043a787a38493527390436372a072a3715371437170313270)) = box27686_19_gram1496_run0 := by decide +kernel

private def box27686_19_gram1496_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1496_run0.bind (run row27686Orientation.signs 15 0x98b6967186217621984096b861a58193978382738073769287a184718741))).map Grid.toRows)
private def box27686_19_gram1496_run32 : Option (Grid 12) := box27686_19_gram1496_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1496_run32_eq : (box27686_19_gram1496_run0.bind (run row27686Orientation.signs 15 0x98b6967186217621984096b861a58193978382738073769287a184718741)) = box27686_19_gram1496_run32 := by decide +kernel

private theorem box27686_19_gram1496_run : box27686_19_gram1495_left.bind (run row27686Orientation.signs 47 0x98b6967186217621984096b861a58193978382738073769287a184718741a621862192a09840974061a592a381939783a273827321738073a6539143904363523270a940984043a787a38493527390436372a072a3715371437170313270) = box27686_19_gram1496_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x98b6967186217621984096b861a58193978382738073769287a184718741a621862192a09840974061a592a381939783a273827321738073a6539143904363523270a940984043a787a38493527390436372a072a3715371437170313270 box27686_19_gram1496_run0_eq (box27686_19_gram1496_run32_eq)

def box27686_19_gram1496 : Tree 12 := .close 47 0x98b6967186217621984096b861a58193978382738073769287a184718741a621862192a09840974061a592a381939783a273827321738073a6539143904363523270a940984043a787a38493527390436372a072a3715371437170313270
private theorem box27686_19_gram1496_checked : box27686_19_gram1496.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1495_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1496_run (by decide +kernel)

private def box27686_19_gram1497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1495_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759671957186217621984061a5978382738073a65376929672635287a184a1874184a092a0a940974092a3849381939783a27352732173807391439043637287a1a0515031403192a03270a94043a78193a983a07391439043a072a3715371437170319840))).map Grid.toRows)
private def box27686_19_gram1497_run0 : Option (Grid 12) := box27686_19_gram1497_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1497_run0_eq : (box27686_19_gram1495_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759671957186217621984061a5978382738073a65376929672635287a184a1874184a092a0a940974092a3849381939783a27352732173807391439043637287a1a0515031403192a03270a94043a78193a983a07391439043a072a3715371437170319840)) = box27686_19_gram1497_run0 := by decide +kernel

private def box27686_19_gram1497_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1497_run0.bind (run row27686Orientation.signs 22 0x86b996b898b696759671957186217621984061a5978382738073a65376929672635287a184a1874184a092a0))).map Grid.toRows)
private def box27686_19_gram1497_run32 : Option (Grid 12) := box27686_19_gram1497_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1497_run32_eq : (box27686_19_gram1497_run0.bind (run row27686Orientation.signs 22 0x86b996b898b696759671957186217621984061a5978382738073a65376929672635287a184a1874184a092a0)) = box27686_19_gram1497_run32 := by decide +kernel

private theorem box27686_19_gram1497_run : box27686_19_gram1495_right.bind (run row27686Orientation.signs 54 0x86b996b898b696759671957186217621984061a5978382738073a65376929672635287a184a1874184a092a0a940974092a3849381939783a27352732173807391439043637287a1a0515031403192a03270a94043a78193a983a07391439043a072a3715371437170319840) = box27686_19_gram1497_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x86b996b898b696759671957186217621984061a5978382738073a65376929672635287a184a1874184a092a0a940974092a3849381939783a27352732173807391439043637287a1a0515031403192a03270a94043a78193a983a07391439043a072a3715371437170319840 box27686_19_gram1497_run0_eq (box27686_19_gram1497_run32_eq)

def box27686_19_gram1497 : Tree 12 := .close 54 0x86b996b898b696759671957186217621984061a5978382738073a65376929672635287a184a1874184a092a0a940974092a3849381939783a27352732173807391439043637287a1a0515031403192a03270a94043a78193a983a07391439043a072a3715371437170319840
private theorem box27686_19_gram1497_checked : box27686_19_gram1497.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1495_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1497_run (by decide +kernel)

def box27686_19_gram1495 : Tree 12 := .split 28 0x847187a181939840807387a1847181939840847184a08493819380735073914376a24031984084a743a787a3a273a07387a175a1a471a371 3 7 (70695996724500) box27686_19_gram1496 box27686_19_gram1497
private theorem box27686_19_gram1495_checked : box27686_19_gram1495.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1493_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1495_run box27686_19_gram1495_left_eq box27686_19_gram1495_right_eq box27686_19_gram1496_checked box27686_19_gram1497_checked

def box27686_19_gram1493 : Tree 12 := .split 16 0x8493984084a0217380734031327084a787a3a0739143a072a471a37143717031 1 10 (127148088925996) box27686_19_gram1494 box27686_19_gram1495
private theorem box27686_19_gram1493_checked : box27686_19_gram1493.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1492_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1493_run box27686_19_gram1493_left_eq box27686_19_gram1493_right_eq box27686_19_gram1494_checked box27686_19_gram1495_checked

private def box27686_19_gram1498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1492_right.bind (run row27686Orientation.signs 21 0x8493503198405341807350735471537195414031327084a787a3a07287a175a1a4715471a37143717031))).map Grid.toRows)
private def box27686_19_gram1498_run0 : Option (Grid 12) := box27686_19_gram1498_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1498_run0_eq : (box27686_19_gram1492_right.bind (run row27686Orientation.signs 21 0x8493503198405341807350735471537195414031327084a787a3a07287a175a1a4715471a37143717031)) = box27686_19_gram1498_run0 := by decide +kernel

private theorem box27686_19_gram1498_run : box27686_19_gram1492_right.bind (run row27686Orientation.signs 21 0x8493503198405341807350735471537195414031327084a787a3a07287a175a1a4715471a37143717031) = box27686_19_gram1498_run0 :=
  box27686_19_gram1498_run0_eq

private def box27686_19_gram1498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1498_run0 0 0 1 10 (127148088925996) false).map Grid.toRows)
private def box27686_19_gram1498_left : Option (Grid 12) := box27686_19_gram1498_leftRows.map Grid.ofRows
private theorem box27686_19_gram1498_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1498_run0 0 0 1 10 (127148088925996) false = box27686_19_gram1498_left := by decide +kernel

private def box27686_19_gram1498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1498_run0 0 0 1 10 (127148088925996) true).map Grid.toRows)
private def box27686_19_gram1498_right : Option (Grid 12) := box27686_19_gram1498_rightRows.map Grid.ofRows
private theorem box27686_19_gram1498_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1498_run0 0 0 1 10 (127148088925996) true = box27686_19_gram1498_right := by decide +kernel

private def box27686_19_gram1499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1498_left.bind (run row27686Orientation.signs 25 0x765387a181939840847184a084938193a073807391436372547170514031984084a743a7a67587a3807387a175a1a471a371))).map Grid.toRows)
private def box27686_19_gram1499_run0 : Option (Grid 12) := box27686_19_gram1499_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1499_run0_eq : (box27686_19_gram1498_left.bind (run row27686Orientation.signs 25 0x765387a181939840847184a084938193a073807391436372547170514031984084a743a7a67587a3807387a175a1a471a371)) = box27686_19_gram1499_run0 := by decide +kernel

private theorem box27686_19_gram1499_run : box27686_19_gram1498_left.bind (run row27686Orientation.signs 25 0x765387a181939840847184a084938193a073807391436372547170514031984084a743a7a67587a3807387a175a1a471a371) = box27686_19_gram1499_run0 :=
  box27686_19_gram1499_run0_eq

private def box27686_19_gram1499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1499_run0 0 0 3 7 (70695996724500) false).map Grid.toRows)
private def box27686_19_gram1499_left : Option (Grid 12) := box27686_19_gram1499_leftRows.map Grid.ofRows
private theorem box27686_19_gram1499_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1499_run0 0 0 3 7 (70695996724500) false = box27686_19_gram1499_left := by decide +kernel

private def box27686_19_gram1499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1499_run0 0 0 3 7 (70695996724500) true).map Grid.toRows)
private def box27686_19_gram1499_right : Option (Grid 12) := box27686_19_gram1499_rightRows.map Grid.ofRows
private theorem box27686_19_gram1499_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1499_run0 0 0 3 7 (70695996724500) true = box27686_19_gram1499_right := by decide +kernel

private def box27686_19_gram1500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1499_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675978387a196719571973186217621984061a581932173a6539543914390437692635284719731403192a03270a940984043a78193a9839783a27382735273a073807391439043a3715371437170313270))).map Grid.toRows)
private def box27686_19_gram1500_run0 : Option (Grid 12) := box27686_19_gram1500_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1500_run0_eq : (box27686_19_gram1499_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675978387a196719571973186217621984061a581932173a6539543914390437692635284719731403192a03270a940984043a78193a9839783a27382735273a073807391439043a3715371437170313270)) = box27686_19_gram1500_run0 := by decide +kernel

private def box27686_19_gram1500_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1500_run0.bind (run row27686Orientation.signs 12 0x86b996b898b69675978387a1967195719731862176219840))).map Grid.toRows)
private def box27686_19_gram1500_run32 : Option (Grid 12) := box27686_19_gram1500_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1500_run32_eq : (box27686_19_gram1500_run0.bind (run row27686Orientation.signs 12 0x86b996b898b69675978387a1967195719731862176219840)) = box27686_19_gram1500_run32 := by decide +kernel

private theorem box27686_19_gram1500_run : box27686_19_gram1499_left.bind (run row27686Orientation.signs 44 0x86b996b898b69675978387a196719571973186217621984061a581932173a6539543914390437692635284719731403192a03270a940984043a78193a9839783a27382735273a073807391439043a3715371437170313270) = box27686_19_gram1500_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x86b996b898b69675978387a196719571973186217621984061a581932173a6539543914390437692635284719731403192a03270a940984043a78193a9839783a27382735273a073807391439043a3715371437170313270 box27686_19_gram1500_run0_eq (box27686_19_gram1500_run32_eq)

def box27686_19_gram1500 : Tree 12 := .close 44 0x86b996b898b69675978387a196719571973186217621984061a581932173a6539543914390437692635284719731403192a03270a940984043a78193a9839783a27382735273a073807391439043a3715371437170313270
private theorem box27686_19_gram1500_checked : box27686_19_gram1500.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1499_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1500_run (by decide +kernel)

private def box27686_19_gram1501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1499_right.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b896a561a596a38273807387a195719731a6218621a940984061a581939783a273827321738073a653954391439043635287a184714031327043a784938193a9835273a07391436372a072a37163715371437170313270))).map Grid.toRows)
private def box27686_19_gram1501_run0 : Option (Grid 12) := box27686_19_gram1501_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1501_run0_eq : (box27686_19_gram1499_right.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b896a561a596a38273807387a195719731a6218621a940984061a581939783a273827321738073a653954391439043635287a184714031327043a784938193a9835273a07391436372a072a37163715371437170313270)) = box27686_19_gram1501_run0 := by decide +kernel

private def box27686_19_gram1501_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1501_run0.bind (run row27686Orientation.signs 20 0x608280726072768160818261862186b996b896a561a596a38273807387a195719731a6218621a940))).map Grid.toRows)
private def box27686_19_gram1501_run32 : Option (Grid 12) := box27686_19_gram1501_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1501_run32_eq : (box27686_19_gram1501_run0.bind (run row27686Orientation.signs 20 0x608280726072768160818261862186b996b896a561a596a38273807387a195719731a6218621a940)) = box27686_19_gram1501_run32 := by decide +kernel

private theorem box27686_19_gram1501_run : box27686_19_gram1499_right.bind (run row27686Orientation.signs 52 0x608280726072768160818261862186b996b896a561a596a38273807387a195719731a6218621a940984061a581939783a273827321738073a653954391439043635287a184714031327043a784938193a9835273a07391436372a072a37163715371437170313270) = box27686_19_gram1501_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x608280726072768160818261862186b996b896a561a596a38273807387a195719731a6218621a940984061a581939783a273827321738073a653954391439043635287a184714031327043a784938193a9835273a07391436372a072a37163715371437170313270 box27686_19_gram1501_run0_eq (box27686_19_gram1501_run32_eq)

def box27686_19_gram1501 : Tree 12 := .close 52 0x608280726072768160818261862186b996b896a561a596a38273807387a195719731a6218621a940984061a581939783a273827321738073a653954391439043635287a184714031327043a784938193a9835273a07391436372a072a37163715371437170313270
private theorem box27686_19_gram1501_checked : box27686_19_gram1501.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1499_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1501_run (by decide +kernel)

def box27686_19_gram1499 : Tree 12 := .split 25 0x765387a181939840847184a084938193a073807391436372547170514031984084a743a7a67587a3807387a175a1a471a371 3 7 (70695996724500) box27686_19_gram1500 box27686_19_gram1501
private theorem box27686_19_gram1499_checked : box27686_19_gram1499.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1498_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1499_run box27686_19_gram1499_left_eq box27686_19_gram1499_right_eq box27686_19_gram1500_checked box27686_19_gram1501_checked

private def box27686_19_gram1502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1498_right.bind (run row27686Orientation.signs 16 0x9840527380736372a051503176a2537184a743a787a3a27387a175a1a471a371))).map Grid.toRows)
private def box27686_19_gram1502_run0 : Option (Grid 12) := box27686_19_gram1502_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1502_run0_eq : (box27686_19_gram1498_right.bind (run row27686Orientation.signs 16 0x9840527380736372a051503176a2537184a743a787a3a27387a175a1a471a371)) = box27686_19_gram1502_run0 := by decide +kernel

private theorem box27686_19_gram1502_run : box27686_19_gram1498_right.bind (run row27686Orientation.signs 16 0x9840527380736372a051503176a2537184a743a787a3a27387a175a1a471a371) = box27686_19_gram1502_run0 :=
  box27686_19_gram1502_run0_eq

private def box27686_19_gram1502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1502_run0 0 0 3 7 (70695996724500) false).map Grid.toRows)
private def box27686_19_gram1502_left : Option (Grid 12) := box27686_19_gram1502_leftRows.map Grid.ofRows
private theorem box27686_19_gram1502_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1502_run0 0 0 3 7 (70695996724500) false = box27686_19_gram1502_left := by decide +kernel

private def box27686_19_gram1502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1502_run0 0 0 3 7 (70695996724500) true).map Grid.toRows)
private def box27686_19_gram1502_right : Option (Grid 12) := box27686_19_gram1502_rightRows.map Grid.ofRows
private theorem box27686_19_gram1502_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1502_run0 0 0 3 7 (70695996724500) true = box27686_19_gram1502_right := by decide +kernel

private def box27686_19_gram1503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1502_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967596719571973186217621984061a58193827321738073765384714031a62184a03270984084a761a587a384938193a27321738073a65391439043a0726352a3715371437170313270))).map Grid.toRows)
private def box27686_19_gram1503_run0 : Option (Grid 12) := box27686_19_gram1503_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1503_run0_eq : (box27686_19_gram1502_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967596719571973186217621984061a58193827321738073765384714031a62184a03270984084a761a587a384938193a27321738073a65391439043a0726352a3715371437170313270)) = box27686_19_gram1503_run0 := by decide +kernel

private def box27686_19_gram1503_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1503_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696759671957197318621))).map Grid.toRows)
private def box27686_19_gram1503_run32 : Option (Grid 12) := box27686_19_gram1503_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1503_run32_eq : (box27686_19_gram1503_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696759671957197318621)) = box27686_19_gram1503_run32 := by decide +kernel

private theorem box27686_19_gram1503_run : box27686_19_gram1502_left.bind (run row27686Orientation.signs 40 0x86b996b898b6967596719571973186217621984061a58193827321738073765384714031a62184a03270984084a761a587a384938193a27321738073a65391439043a0726352a3715371437170313270) = box27686_19_gram1503_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x86b996b898b6967596719571973186217621984061a58193827321738073765384714031a62184a03270984084a761a587a384938193a27321738073a65391439043a0726352a3715371437170313270 box27686_19_gram1503_run0_eq (box27686_19_gram1503_run32_eq)

def box27686_19_gram1503 : Tree 12 := .close 40 0x86b996b898b6967596719571973186217621984061a58193827321738073765384714031a62184a03270984084a761a587a384938193a27321738073a65391439043a0726352a3715371437170313270
private theorem box27686_19_gram1503_checked : box27686_19_gram1503.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1502_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1503_run (by decide +kernel)

private def box27686_19_gram1504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1502_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967596719571973186217621984061a584938193827321738073765398439143904384714031a62198a084a03270a94043a761a587a3a2732173a0738073a653a0726352a371537170313270))).map Grid.toRows)
private def box27686_19_gram1504_run0 : Option (Grid 12) := box27686_19_gram1504_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1504_run0_eq : (box27686_19_gram1502_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967596719571973186217621984061a584938193827321738073765398439143904384714031a62198a084a03270a94043a761a587a3a2732173a0738073a653a0726352a371537170313270)) = box27686_19_gram1504_run0 := by decide +kernel

private def box27686_19_gram1504_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1504_run0.bind (run row27686Orientation.signs 9 0x86b996b898b6967596719571973186217621))).map Grid.toRows)
private def box27686_19_gram1504_run32 : Option (Grid 12) := box27686_19_gram1504_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1504_run32_eq : (box27686_19_gram1504_run0.bind (run row27686Orientation.signs 9 0x86b996b898b6967596719571973186217621)) = box27686_19_gram1504_run32 := by decide +kernel

private theorem box27686_19_gram1504_run : box27686_19_gram1502_right.bind (run row27686Orientation.signs 41 0x86b996b898b6967596719571973186217621984061a584938193827321738073765398439143904384714031a62198a084a03270a94043a761a587a3a2732173a0738073a653a0726352a371537170313270) = box27686_19_gram1504_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x86b996b898b6967596719571973186217621984061a584938193827321738073765398439143904384714031a62198a084a03270a94043a761a587a3a2732173a0738073a653a0726352a371537170313270 box27686_19_gram1504_run0_eq (box27686_19_gram1504_run32_eq)

def box27686_19_gram1504 : Tree 12 := .close 41 0x86b996b898b6967596719571973186217621984061a584938193827321738073765398439143904384714031a62198a084a03270a94043a761a587a3a2732173a0738073a653a0726352a371537170313270
private theorem box27686_19_gram1504_checked : box27686_19_gram1504.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1502_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1504_run (by decide +kernel)

def box27686_19_gram1502 : Tree 12 := .split 16 0x9840527380736372a051503176a2537184a743a787a3a27387a175a1a471a371 3 7 (70695996724500) box27686_19_gram1503 box27686_19_gram1504
private theorem box27686_19_gram1502_checked : box27686_19_gram1502.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1498_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1502_run box27686_19_gram1502_left_eq box27686_19_gram1502_right_eq box27686_19_gram1503_checked box27686_19_gram1504_checked

def box27686_19_gram1498 : Tree 12 := .split 21 0x8493503198405341807350735471537195414031327084a787a3a07287a175a1a4715471a37143717031 1 10 (127148088925996) box27686_19_gram1499 box27686_19_gram1502
private theorem box27686_19_gram1498_checked : box27686_19_gram1498.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1492_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1498_run box27686_19_gram1498_left_eq box27686_19_gram1498_right_eq box27686_19_gram1499_checked box27686_19_gram1502_checked

def box27686_19_gram1492 : Tree 12 := .split 3 0x923043a7a371 1 7 (-58290243255845) box27686_19_gram1493 box27686_19_gram1498
theorem box27686_19_gram1492_checked : box27686_19_gram1492.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1491_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1492_run box27686_19_gram1492_left_eq box27686_19_gram1492_right_eq box27686_19_gram1493_checked box27686_19_gram1498_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
