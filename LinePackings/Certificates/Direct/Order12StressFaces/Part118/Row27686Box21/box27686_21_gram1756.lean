module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram1756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1736_right.bind (run row27686Orientation.signs 2 0xa273a371))).map Grid.toRows)
private def box27686_21_gram1756_run0 : Option (Grid 12) := box27686_21_gram1756_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1756_run0_eq : (box27686_21_gram1736_right.bind (run row27686Orientation.signs 2 0xa273a371)) = box27686_21_gram1756_run0 := by decide +kernel

private theorem box27686_21_gram1756_run : box27686_21_gram1736_right.bind (run row27686Orientation.signs 2 0xa273a371) = box27686_21_gram1756_run0 :=
  box27686_21_gram1756_run0_eq

private def box27686_21_gram1756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1756_run0 0 0 1 7 (-59244553927813) false).map Grid.toRows)
private def box27686_21_gram1756_left : Option (Grid 12) := box27686_21_gram1756_leftRows.map Grid.ofRows
private theorem box27686_21_gram1756_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1756_run0 0 0 1 7 (-59244553927813) false = box27686_21_gram1756_left := by decide +kernel

private def box27686_21_gram1756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1756_run0 0 0 1 7 (-59244553927813) true).map Grid.toRows)
private def box27686_21_gram1756_right : Option (Grid 12) := box27686_21_gram1756_rightRows.map Grid.ofRows
private theorem box27686_21_gram1756_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1756_run0 0 0 1 7 (-59244553927813) true = box27686_21_gram1756_right := by decide +kernel

private def box27686_21_gram1757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1756_left.bind (run row27686Orientation.signs 32 0x98b696758621762182a098409740954086b9967561758493984380439571762184a061a59753765391438043a2714031a62198a084a0a94095402130632043a7a07380736152a2715271a451435154315031403160213270213043a787a354715371a451705195415431327084a743a7a37575a1a471a37153713271705175317031))).map Grid.toRows)
private def box27686_21_gram1757_run0 : Option (Grid 12) := box27686_21_gram1757_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1757_run0_eq : (box27686_21_gram1756_left.bind (run row27686Orientation.signs 32 0x98b696758621762182a098409740954086b9967561758493984380439571762184a061a59753765391438043a2714031a62198a084a0a94095402130632043a7a07380736152a2715271a451435154315031403160213270213043a787a354715371a451705195415431327084a743a7a37575a1a471a37153713271705175317031)) = box27686_21_gram1757_run0 := by decide +kernel

private def box27686_21_gram1757_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1757_run0.bind (run row27686Orientation.signs 32 0x98b696758621762182a098409740954086b9967561758493984380439571762184a061a59753765391438043a2714031a62198a084a0a94095402130632043a7a073))).map Grid.toRows)
private def box27686_21_gram1757_run32 : Option (Grid 12) := box27686_21_gram1757_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1757_run32_eq : (box27686_21_gram1757_run0.bind (run row27686Orientation.signs 32 0x98b696758621762182a098409740954086b9967561758493984380439571762184a061a59753765391438043a2714031a62198a084a0a94095402130632043a7a073)) = box27686_21_gram1757_run32 := by decide +kernel

private def box27686_21_gram1757_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1757_run32.bind (run row27686Orientation.signs 1 0x98b6))).map Grid.toRows)
private def box27686_21_gram1757_run64 : Option (Grid 12) := box27686_21_gram1757_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1757_run64_eq : (box27686_21_gram1757_run32.bind (run row27686Orientation.signs 1 0x98b6)) = box27686_21_gram1757_run64 := by decide +kernel

private theorem box27686_21_gram1757_run : box27686_21_gram1756_left.bind (run row27686Orientation.signs 65 0x98b696758621762182a098409740954086b9967561758493984380439571762184a061a59753765391438043a2714031a62198a084a0a94095402130632043a7a07380736152a2715271a451435154315031403160213270213043a787a354715371a451705195415431327084a743a7a37575a1a471a37153713271705175317031) = box27686_21_gram1757_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x98b696758621762182a098409740954086b9967561758493984380439571762184a061a59753765391438043a2714031a62198a084a0a94095402130632043a7a07380736152a2715271a451435154315031403160213270213043a787a354715371a451705195415431327084a743a7a37575a1a471a37153713271705175317031 box27686_21_gram1757_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x98b696758621762182a098409740954086b9967561758493984380439571762184a061a59753765391438043a2714031a62198a084a0a94095402130632043a7a073 box27686_21_gram1757_run32_eq (box27686_21_gram1757_run64_eq))

def box27686_21_gram1757 : Tree 12 := .close 65 0x98b696758621762182a098409740954086b9967561758493984380439571762184a061a59753765391438043a2714031a62198a084a0a94095402130632043a7a07380736152a2715271a451435154315031403160213270213043a787a354715371a451705195415431327084a743a7a37575a1a471a37153713271705175317031
private theorem box27686_21_gram1757_checked : box27686_21_gram1757.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1756_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1757_run (by decide +kernel)

private def box27686_21_gram1758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1756_right.bind (run row27686Orientation.signs 7 0x3270705132a775a1a37197317031))).map Grid.toRows)
private def box27686_21_gram1758_run0 : Option (Grid 12) := box27686_21_gram1758_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1758_run0_eq : (box27686_21_gram1756_right.bind (run row27686Orientation.signs 7 0x3270705132a775a1a37197317031)) = box27686_21_gram1758_run0 := by decide +kernel

private theorem box27686_21_gram1758_run : box27686_21_gram1756_right.bind (run row27686Orientation.signs 7 0x3270705132a775a1a37197317031) = box27686_21_gram1758_run0 :=
  box27686_21_gram1758_run0_eq

private def box27686_21_gram1758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1758_run0 0 0 1 10 (127832457398717) false).map Grid.toRows)
private def box27686_21_gram1758_left : Option (Grid 12) := box27686_21_gram1758_leftRows.map Grid.ofRows
private theorem box27686_21_gram1758_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1758_run0 0 0 1 10 (127832457398717) false = box27686_21_gram1758_left := by decide +kernel

private def box27686_21_gram1758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1758_run0 0 0 1 10 (127832457398717) true).map Grid.toRows)
private def box27686_21_gram1758_right : Option (Grid 12) := box27686_21_gram1758_rightRows.map Grid.ofRows
private theorem box27686_21_gram1758_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1758_run0 0 0 1 10 (127832457398717) true = box27686_21_gram1758_right := by decide +kernel

private def box27686_21_gram1759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1758_left.bind (run row27686Orientation.signs 18 0x503198a03270a940807391436072547153717051403143a787a3a07375a1a471a371a051))).map Grid.toRows)
private def box27686_21_gram1759_run0 : Option (Grid 12) := box27686_21_gram1759_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1759_run0_eq : (box27686_21_gram1758_left.bind (run row27686Orientation.signs 18 0x503198a03270a940807391436072547153717051403143a787a3a07375a1a471a371a051)) = box27686_21_gram1759_run0 := by decide +kernel

private theorem box27686_21_gram1759_run : box27686_21_gram1758_left.bind (run row27686Orientation.signs 18 0x503198a03270a940807391436072547153717051403143a787a3a07375a1a471a371a051) = box27686_21_gram1759_run0 :=
  box27686_21_gram1759_run0_eq

private def box27686_21_gram1759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1759_run0 0 0 3 7 (106995350528191) false).map Grid.toRows)
private def box27686_21_gram1759_left : Option (Grid 12) := box27686_21_gram1759_leftRows.map Grid.ofRows
private theorem box27686_21_gram1759_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1759_run0 0 0 3 7 (106995350528191) false = box27686_21_gram1759_left := by decide +kernel

private def box27686_21_gram1759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1759_run0 0 0 3 7 (106995350528191) true).map Grid.toRows)
private def box27686_21_gram1759_right : Option (Grid 12) := box27686_21_gram1759_rightRows.map Grid.ofRows
private theorem box27686_21_gram1759_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1759_run0 0 0 3 7 (106995350528191) true = box27686_21_gram1759_right := by decide +kernel

private def box27686_21_gram1760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1759_left.bind (run row27686Orientation.signs 32 0x862186b996b89675617598438621762184a082a061a58193807376a29731a621213095439143615252a19571a2713270213043a732a787a384935273a37170313270))).map Grid.toRows)
private def box27686_21_gram1760_run0 : Option (Grid 12) := box27686_21_gram1760_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1760_run0_eq : (box27686_21_gram1759_left.bind (run row27686Orientation.signs 32 0x862186b996b89675617598438621762184a082a061a58193807376a29731a621213095439143615252a19571a2713270213043a732a787a384935273a37170313270)) = box27686_21_gram1760_run0 := by decide +kernel

private def box27686_21_gram1760_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1760_run0.bind (run row27686Orientation.signs 1 0x8621))).map Grid.toRows)
private def box27686_21_gram1760_run32 : Option (Grid 12) := box27686_21_gram1760_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1760_run32_eq : (box27686_21_gram1760_run0.bind (run row27686Orientation.signs 1 0x8621)) = box27686_21_gram1760_run32 := by decide +kernel

private theorem box27686_21_gram1760_run : box27686_21_gram1759_left.bind (run row27686Orientation.signs 33 0x862186b996b89675617598438621762184a082a061a58193807376a29731a621213095439143615252a19571a2713270213043a732a787a384935273a37170313270) = box27686_21_gram1760_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x862186b996b89675617598438621762184a082a061a58193807376a29731a621213095439143615252a19571a2713270213043a732a787a384935273a37170313270 box27686_21_gram1760_run0_eq (box27686_21_gram1760_run32_eq)

def box27686_21_gram1760 : Tree 12 := .close 33 0x862186b996b89675617598438621762184a082a061a58193807376a29731a621213095439143615252a19571a2713270213043a732a787a384935273a37170313270
private theorem box27686_21_gram1760_checked : box27686_21_gram1760.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1759_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1760_run (by decide +kernel)

private def box27686_21_gram1761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1759_right.bind (run row27686Orientation.signs 32 0x862182a086b996b896756175984380439571a27197418621762184a082a0213061a5849381938273a653765395439143635252a19571403132702130632043a732a7607587a35273a073a3715371327175317031))).map Grid.toRows)
private def box27686_21_gram1761_run0 : Option (Grid 12) := box27686_21_gram1761_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1761_run0_eq : (box27686_21_gram1759_right.bind (run row27686Orientation.signs 32 0x862182a086b996b896756175984380439571a27197418621762184a082a0213061a5849381938273a653765395439143635252a19571403132702130632043a732a7607587a35273a073a3715371327175317031)) = box27686_21_gram1761_run0 := by decide +kernel

private def box27686_21_gram1761_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1761_run0.bind (run row27686Orientation.signs 10 0x862182a086b996b896756175984380439571a271))).map Grid.toRows)
private def box27686_21_gram1761_run32 : Option (Grid 12) := box27686_21_gram1761_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1761_run32_eq : (box27686_21_gram1761_run0.bind (run row27686Orientation.signs 10 0x862182a086b996b896756175984380439571a271)) = box27686_21_gram1761_run32 := by decide +kernel

private theorem box27686_21_gram1761_run : box27686_21_gram1759_right.bind (run row27686Orientation.signs 42 0x862182a086b996b896756175984380439571a27197418621762184a082a0213061a5849381938273a653765395439143635252a19571403132702130632043a732a7607587a35273a073a3715371327175317031) = box27686_21_gram1761_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x862182a086b996b896756175984380439571a27197418621762184a082a0213061a5849381938273a653765395439143635252a19571403132702130632043a732a7607587a35273a073a3715371327175317031 box27686_21_gram1761_run0_eq (box27686_21_gram1761_run32_eq)

def box27686_21_gram1761 : Tree 12 := .close 42 0x862182a086b996b896756175984380439571a27197418621762184a082a0213061a5849381938273a653765395439143635252a19571403132702130632043a732a7607587a35273a073a3715371327175317031
private theorem box27686_21_gram1761_checked : box27686_21_gram1761.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1759_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1761_run (by decide +kernel)

def box27686_21_gram1759 : Tree 12 := .split 18 0x503198a03270a940807391436072547153717051403143a787a3a07375a1a471a371a051 3 7 (106995350528191) box27686_21_gram1760 box27686_21_gram1761
private theorem box27686_21_gram1759_checked : box27686_21_gram1759.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1758_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1759_run box27686_21_gram1759_left_eq box27686_21_gram1759_right_eq box27686_21_gram1760_checked box27686_21_gram1761_checked

private def box27686_21_gram1762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1758_right.bind (run row27686Orientation.signs 32 0x862182a086b996b898b661a596758073a67182618621762182a086b99675617587a39753a372a271762198a03270a9409540213061a5807376a270a29571a0515031a62132709143615252a154715371a271527170514031213043a732a787a375a1a471a371))).map Grid.toRows)
private def box27686_21_gram1762_run0 : Option (Grid 12) := box27686_21_gram1762_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1762_run0_eq : (box27686_21_gram1758_right.bind (run row27686Orientation.signs 32 0x862182a086b996b898b661a596758073a67182618621762182a086b99675617587a39753a372a271762198a03270a9409540213061a5807376a270a29571a0515031a62132709143615252a154715371a271527170514031213043a732a787a375a1a471a371)) = box27686_21_gram1762_run0 := by decide +kernel

private def box27686_21_gram1762_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1762_run0.bind (run row27686Orientation.signs 19 0x862182a086b996b898b661a596758073a67182618621762182a086b99675617587a39753a372))).map Grid.toRows)
private def box27686_21_gram1762_run32 : Option (Grid 12) := box27686_21_gram1762_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1762_run32_eq : (box27686_21_gram1762_run0.bind (run row27686Orientation.signs 19 0x862182a086b996b898b661a596758073a67182618621762182a086b99675617587a39753a372)) = box27686_21_gram1762_run32 := by decide +kernel

private theorem box27686_21_gram1762_run : box27686_21_gram1758_right.bind (run row27686Orientation.signs 51 0x862182a086b996b898b661a596758073a67182618621762182a086b99675617587a39753a372a271762198a03270a9409540213061a5807376a270a29571a0515031a62132709143615252a154715371a271527170514031213043a732a787a375a1a471a371) = box27686_21_gram1762_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x862182a086b996b898b661a596758073a67182618621762182a086b99675617587a39753a372a271762198a03270a9409540213061a5807376a270a29571a0515031a62132709143615252a154715371a271527170514031213043a732a787a375a1a471a371 box27686_21_gram1762_run0_eq (box27686_21_gram1762_run32_eq)

def box27686_21_gram1762 : Tree 12 := .close 51 0x862182a086b996b898b661a596758073a67182618621762182a086b99675617587a39753a372a271762198a03270a9409540213061a5807376a270a29571a0515031a62132709143615252a154715371a271527170514031213043a732a787a375a1a471a371
private theorem box27686_21_gram1762_checked : box27686_21_gram1762.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1758_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1762_run (by decide +kernel)

def box27686_21_gram1758 : Tree 12 := .split 7 0x3270705132a775a1a37197317031 1 10 (127832457398717) box27686_21_gram1759 box27686_21_gram1762
private theorem box27686_21_gram1758_checked : box27686_21_gram1758.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1756_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1758_run box27686_21_gram1758_left_eq box27686_21_gram1758_right_eq box27686_21_gram1759_checked box27686_21_gram1762_checked

def box27686_21_gram1756 : Tree 12 := .split 2 0xa273a371 1 7 (-59244553927813) box27686_21_gram1757 box27686_21_gram1758
theorem box27686_21_gram1756_checked : box27686_21_gram1756.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1736_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1756_run box27686_21_gram1756_left_eq box27686_21_gram1756_right_eq box27686_21_gram1757_checked box27686_21_gram1758_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
