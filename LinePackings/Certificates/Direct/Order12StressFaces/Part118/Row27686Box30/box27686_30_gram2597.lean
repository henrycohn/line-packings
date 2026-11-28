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
private def box27686_30_gram2597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2585_right.bind (run row27686Orientation.signs 10 0x637232a0a27332a043a7a273a07375a1a371a031))).map Grid.toRows)
private def box27686_30_gram2597_run0 : Option (Grid 12) := box27686_30_gram2597_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2597_run0_eq : (box27686_30_gram2585_right.bind (run row27686Orientation.signs 10 0x637232a0a27332a043a7a273a07375a1a371a031)) = box27686_30_gram2597_run0 := by decide +kernel

private theorem box27686_30_gram2597_run : box27686_30_gram2585_right.bind (run row27686Orientation.signs 10 0x637232a0a27332a043a7a273a07375a1a371a031) = box27686_30_gram2597_run0 :=
  box27686_30_gram2597_run0_eq

private def box27686_30_gram2597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2597_run0 0 0 1 7 (-62734214503372) false).map Grid.toRows)
private def box27686_30_gram2597_left : Option (Grid 12) := box27686_30_gram2597_leftRows.map Grid.ofRows
private theorem box27686_30_gram2597_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2597_run0 0 0 1 7 (-62734214503372) false = box27686_30_gram2597_left := by decide +kernel

private def box27686_30_gram2597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2597_run0 0 0 1 7 (-62734214503372) true).map Grid.toRows)
private def box27686_30_gram2597_right : Option (Grid 12) := box27686_30_gram2597_rightRows.map Grid.ofRows
private theorem box27686_30_gram2597_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2597_run0 0 0 1 7 (-62734214503372) true = box27686_30_gram2597_right := by decide +kernel

private def box27686_30_gram2598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2597_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a273217332a0a273a6537692635292a032a0a940974084a7a27352739143904387a153719731a031403132a043a7a67587a3a273a073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_30_gram2598_run0 : Option (Grid 12) := box27686_30_gram2598_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2598_run0_eq : (box27686_30_gram2597_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a273217332a0a273a6537692635292a032a0a940974084a7a27352739143904387a153719731a031403132a043a7a67587a3a273a073914375a1a471a37143717031)) = box27686_30_gram2598_run0 := by decide +kernel

private def box27686_30_gram2598_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2598_run0.bind (run row27686Orientation.signs 6 0x61a5a62161a5a62161a5a273))).map Grid.toRows)
private def box27686_30_gram2598_run32 : Option (Grid 12) := box27686_30_gram2598_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2598_run32_eq : (box27686_30_gram2598_run0.bind (run row27686Orientation.signs 6 0x61a5a62161a5a62161a5a273)) = box27686_30_gram2598_run32 := by decide +kernel

private theorem box27686_30_gram2598_run : box27686_30_gram2597_left.bind (run row27686Orientation.signs 38 0x61a5a62161a5a62161a5a273217332a0a273a6537692635292a032a0a940974084a7a27352739143904387a153719731a031403132a043a7a67587a3a273a073914375a1a471a37143717031) = box27686_30_gram2598_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x61a5a62161a5a62161a5a273217332a0a273a6537692635292a032a0a940974084a7a27352739143904387a153719731a031403132a043a7a67587a3a273a073914375a1a471a37143717031 box27686_30_gram2598_run0_eq (box27686_30_gram2598_run32_eq)

private def box27686_30_gram2598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2598_run32 0 0 3 7 (39405954205447) false).map Grid.toRows)
private def box27686_30_gram2598_left : Option (Grid 12) := box27686_30_gram2598_leftRows.map Grid.ofRows
private theorem box27686_30_gram2598_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2598_run32 0 0 3 7 (39405954205447) false = box27686_30_gram2598_left := by decide +kernel

private def box27686_30_gram2598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2598_run32 0 0 3 7 (39405954205447) true).map Grid.toRows)
private def box27686_30_gram2598_right : Option (Grid 12) := box27686_30_gram2598_rightRows.map Grid.ofRows
private theorem box27686_30_gram2598_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2598_run32 0 0 3 7 (39405954205447) true = box27686_30_gram2598_right := by decide +kernel

private def box27686_30_gram2599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2598_left.bind (run row27686Orientation.signs 32 0x86b996b898b6987396719731862176219740914086b981a761a590a398738273217396714031a621762132a0a9409840974061a597a387a3a2732173a07380739143a37143717031a621))).map Grid.toRows)
private def box27686_30_gram2599_run0 : Option (Grid 12) := box27686_30_gram2599_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2599_run0_eq : (box27686_30_gram2598_left.bind (run row27686Orientation.signs 32 0x86b996b898b6987396719731862176219740914086b981a761a590a398738273217396714031a621762132a0a9409840974061a597a387a3a2732173a07380739143a37143717031a621)) = box27686_30_gram2599_run0 := by decide +kernel

private def box27686_30_gram2599_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2599_run0.bind (run row27686Orientation.signs 5 0x86b996b898b698739671))).map Grid.toRows)
private def box27686_30_gram2599_run32 : Option (Grid 12) := box27686_30_gram2599_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2599_run32_eq : (box27686_30_gram2599_run0.bind (run row27686Orientation.signs 5 0x86b996b898b698739671)) = box27686_30_gram2599_run32 := by decide +kernel

private theorem box27686_30_gram2599_run : box27686_30_gram2598_left.bind (run row27686Orientation.signs 37 0x86b996b898b6987396719731862176219740914086b981a761a590a398738273217396714031a621762132a0a9409840974061a597a387a3a2732173a07380739143a37143717031a621) = box27686_30_gram2599_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x86b996b898b6987396719731862176219740914086b981a761a590a398738273217396714031a621762132a0a9409840974061a597a387a3a2732173a07380739143a37143717031a621 box27686_30_gram2599_run0_eq (box27686_30_gram2599_run32_eq)

def box27686_30_gram2599 : Tree 12 := .close 37 0x86b996b898b6987396719731862176219740914086b981a761a590a398738273217396714031a621762132a0a9409840974061a597a387a3a2732173a07380739143a37143717031a621
private theorem box27686_30_gram2599_checked : box27686_30_gram2599.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2598_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2599_run (by decide +kernel)

private def box27686_30_gram2600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2598_right.bind (run row27686Orientation.signs 32 0x9761762196b898b661a59873217396719731a6218621762132a09740914086b961a59873a27382732173914396714031a621762132a098409740914043a761a597a387a381a390a380a3a2732173a073a3717031a621))).map Grid.toRows)
private def box27686_30_gram2600_run0 : Option (Grid 12) := box27686_30_gram2600_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2600_run0_eq : (box27686_30_gram2598_right.bind (run row27686Orientation.signs 32 0x9761762196b898b661a59873217396719731a6218621762132a09740914086b961a59873a27382732173914396714031a621762132a098409740914043a761a597a387a381a390a380a3a2732173a073a3717031a621)) = box27686_30_gram2600_run0 := by decide +kernel

private def box27686_30_gram2600_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2600_run0.bind (run row27686Orientation.signs 11 0x9761762196b898b661a59873217396719731a6218621))).map Grid.toRows)
private def box27686_30_gram2600_run32 : Option (Grid 12) := box27686_30_gram2600_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2600_run32_eq : (box27686_30_gram2600_run0.bind (run row27686Orientation.signs 11 0x9761762196b898b661a59873217396719731a6218621)) = box27686_30_gram2600_run32 := by decide +kernel

private theorem box27686_30_gram2600_run : box27686_30_gram2598_right.bind (run row27686Orientation.signs 43 0x9761762196b898b661a59873217396719731a6218621762132a09740914086b961a59873a27382732173914396714031a621762132a098409740914043a761a597a387a381a390a380a3a2732173a073a3717031a621) = box27686_30_gram2600_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x9761762196b898b661a59873217396719731a6218621762132a09740914086b961a59873a27382732173914396714031a621762132a098409740914043a761a597a387a381a390a380a3a2732173a073a3717031a621 box27686_30_gram2600_run0_eq (box27686_30_gram2600_run32_eq)

def box27686_30_gram2600 : Tree 12 := .close 43 0x9761762196b898b661a59873217396719731a6218621762132a09740914086b961a59873a27382732173914396714031a621762132a098409740914043a761a597a387a381a390a380a3a2732173a073a3717031a621
private theorem box27686_30_gram2600_checked : box27686_30_gram2600.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2598_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2600_run (by decide +kernel)

def box27686_30_gram2598 : Tree 12 := .split 38 0x61a5a62161a5a62161a5a273217332a0a273a6537692635292a032a0a940974084a7a27352739143904387a153719731a031403132a043a7a67587a3a273a073914375a1a471a37143717031 3 7 (39405954205447) box27686_30_gram2599 box27686_30_gram2600
private theorem box27686_30_gram2598_checked : box27686_30_gram2598.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2597_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2598_run box27686_30_gram2598_left_eq box27686_30_gram2598_right_eq box27686_30_gram2599_checked box27686_30_gram2600_checked

private def box27686_30_gram2601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2597_right.bind (run row27686Orientation.signs 32 0x81b6b17661a5b173b781b761a6218621762161a5b17521a3b193b573a27382732173b781a62132a0914081a761a5a675b794b384b18421a3b193a2732173a65376539143635287a19731a031403132a0b3a884a743a787a375a381a3a2735273a073914387a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_30_gram2601_run0 : Option (Grid 12) := box27686_30_gram2601_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2601_run0_eq : (box27686_30_gram2597_right.bind (run row27686Orientation.signs 32 0x81b6b17661a5b173b781b761a6218621762161a5b17521a3b193b573a27382732173b781a62132a0914081a761a5a675b794b384b18421a3b193a2732173a65376539143635287a19731a031403132a0b3a884a743a787a375a381a3a2735273a073914387a175a1a471a371537143717031)) = box27686_30_gram2601_run0 := by decide +kernel

private def box27686_30_gram2601_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2601_run0.bind (run row27686Orientation.signs 25 0x81b6b17661a5b173b781b761a6218621762161a5b17521a3b193b573a27382732173b781a62132a0914081a761a5a675b794))).map Grid.toRows)
private def box27686_30_gram2601_run32 : Option (Grid 12) := box27686_30_gram2601_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2601_run32_eq : (box27686_30_gram2601_run0.bind (run row27686Orientation.signs 25 0x81b6b17661a5b173b781b761a6218621762161a5b17521a3b193b573a27382732173b781a62132a0914081a761a5a675b794)) = box27686_30_gram2601_run32 := by decide +kernel

private theorem box27686_30_gram2601_run : box27686_30_gram2597_right.bind (run row27686Orientation.signs 57 0x81b6b17661a5b173b781b761a6218621762161a5b17521a3b193b573a27382732173b781a62132a0914081a761a5a675b794b384b18421a3b193a2732173a65376539143635287a19731a031403132a0b3a884a743a787a375a381a3a2735273a073914387a175a1a471a371537143717031) = box27686_30_gram2601_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x81b6b17661a5b173b781b761a6218621762161a5b17521a3b193b573a27382732173b781a62132a0914081a761a5a675b794b384b18421a3b193a2732173a65376539143635287a19731a031403132a0b3a884a743a787a375a381a3a2735273a073914387a175a1a471a371537143717031 box27686_30_gram2601_run0_eq (box27686_30_gram2601_run32_eq)

def box27686_30_gram2601 : Tree 12 := .close 57 0x81b6b17661a5b173b781b761a6218621762161a5b17521a3b193b573a27382732173b781a62132a0914081a761a5a675b794b384b18421a3b193a2732173a65376539143635287a19731a031403132a0b3a884a743a787a375a381a3a2735273a073914387a175a1a471a371537143717031
private theorem box27686_30_gram2601_checked : box27686_30_gram2601.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2597_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2601_run (by decide +kernel)

def box27686_30_gram2597 : Tree 12 := .split 10 0x637232a0a27332a043a7a273a07375a1a371a031 1 7 (-62734214503372) box27686_30_gram2598 box27686_30_gram2601
theorem box27686_30_gram2597_checked : box27686_30_gram2597.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2585_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2597_run box27686_30_gram2597_left_eq box27686_30_gram2597_right_eq box27686_30_gram2598_checked box27686_30_gram2601_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
