module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram826_left.bind (run row27686Orientation.signs 1 0xa941))).map Grid.toRows)
private def box27686_29_gram827_run0 : Option (Grid 12) := box27686_29_gram827_run0Rows.map Grid.ofRows
private theorem box27686_29_gram827_run0_eq : (box27686_29_gram826_left.bind (run row27686Orientation.signs 1 0xa941)) = box27686_29_gram827_run0 := by decide +kernel

private theorem box27686_29_gram827_run : box27686_29_gram826_left.bind (run row27686Orientation.signs 1 0xa941) = box27686_29_gram827_run0 :=
  box27686_29_gram827_run0_eq

private def box27686_29_gram827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram827_run0 0 0 3 7 (9634827184666) false).map Grid.toRows)
private def box27686_29_gram827_left : Option (Grid 12) := box27686_29_gram827_leftRows.map Grid.ofRows
private theorem box27686_29_gram827_left_eq : splitChild? row27686Orientation.signs box27686_29_gram827_run0 0 0 3 7 (9634827184666) false = box27686_29_gram827_left := by decide +kernel

private def box27686_29_gram827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram827_run0 0 0 3 7 (9634827184666) true).map Grid.toRows)
private def box27686_29_gram827_right : Option (Grid 12) := box27686_29_gram827_rightRows.map Grid.ofRows
private theorem box27686_29_gram827_right_eq : splitChild? row27686Orientation.signs box27686_29_gram827_run0 0 0 3 7 (9634827184666) true = box27686_29_gram827_right := by decide +kernel

private def box27686_29_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram827_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_29_gram828_run0 : Option (Grid 12) := box27686_29_gram828_run0Rows.map Grid.ofRows
private theorem box27686_29_gram828_run0_eq : (box27686_29_gram827_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_29_gram828_run0 := by decide +kernel

private theorem box27686_29_gram828_run : box27686_29_gram827_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_29_gram828_run0 :=
  box27686_29_gram828_run0_eq

private def box27686_29_gram828_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram828_run0 0 0 1 7 (-108078129635757) false).map Grid.toRows)
private def box27686_29_gram828_left : Option (Grid 12) := box27686_29_gram828_leftRows.map Grid.ofRows
private theorem box27686_29_gram828_left_eq : splitChild? row27686Orientation.signs box27686_29_gram828_run0 0 0 1 7 (-108078129635757) false = box27686_29_gram828_left := by decide +kernel

private def box27686_29_gram828_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram828_run0 0 0 1 7 (-108078129635757) true).map Grid.toRows)
private def box27686_29_gram828_right : Option (Grid 12) := box27686_29_gram828_rightRows.map Grid.ofRows
private theorem box27686_29_gram828_right_eq : splitChild? row27686Orientation.signs box27686_29_gram828_run0 0 0 1 7 (-108078129635757) true = box27686_29_gram828_right := by decide +kernel

private def box27686_29_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram828_left.bind (run row27686Orientation.signs 22 0xa94098408091847184a787938493917390738073987197409140403187a3a0739143a471a371437197417031))).map Grid.toRows)
private def box27686_29_gram829_run0 : Option (Grid 12) := box27686_29_gram829_run0Rows.map Grid.ofRows
private theorem box27686_29_gram829_run0_eq : (box27686_29_gram828_left.bind (run row27686Orientation.signs 22 0xa94098408091847184a787938493917390738073987197409140403187a3a0739143a471a371437197417031)) = box27686_29_gram829_run0 := by decide +kernel

private theorem box27686_29_gram829_run : box27686_29_gram828_left.bind (run row27686Orientation.signs 22 0xa94098408091847184a787938493917390738073987197409140403187a3a0739143a471a371437197417031) = box27686_29_gram829_run0 :=
  box27686_29_gram829_run0_eq

private def box27686_29_gram829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram829_run0 0 0 1 10 (130234901195555) false).map Grid.toRows)
private def box27686_29_gram829_left : Option (Grid 12) := box27686_29_gram829_leftRows.map Grid.ofRows
private theorem box27686_29_gram829_left_eq : splitChild? row27686Orientation.signs box27686_29_gram829_run0 0 0 1 10 (130234901195555) false = box27686_29_gram829_left := by decide +kernel

private def box27686_29_gram829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram829_run0 0 0 1 10 (130234901195555) true).map Grid.toRows)
private def box27686_29_gram829_right : Option (Grid 12) := box27686_29_gram829_rightRows.map Grid.ofRows
private theorem box27686_29_gram829_right_eq : splitChild? row27686Orientation.signs box27686_29_gram829_run0 0 0 1 10 (130234901195555) true = box27686_29_gram829_right := by decide +kernel

private def box27686_29_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram829_left.bind (run row27686Orientation.signs 13 0xa983a34198a0a490a370a94090a4a094a983a073a471a371a341))).map Grid.toRows)
private def box27686_29_gram830_run0 : Option (Grid 12) := box27686_29_gram830_run0Rows.map Grid.ofRows
private theorem box27686_29_gram830_run0_eq : (box27686_29_gram829_left.bind (run row27686Orientation.signs 13 0xa983a34198a0a490a370a94090a4a094a983a073a471a371a341)) = box27686_29_gram830_run0 := by decide +kernel

private theorem box27686_29_gram830_run : box27686_29_gram829_left.bind (run row27686Orientation.signs 13 0xa983a34198a0a490a370a94090a4a094a983a073a471a371a341) = box27686_29_gram830_run0 :=
  box27686_29_gram830_run0_eq

def box27686_29_gram830 : Tree 12 := .close 13 0xa983a34198a0a490a370a94090a4a094a983a073a471a371a341
private theorem box27686_29_gram830_checked : box27686_29_gram830.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram829_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram830_run (by decide +kernel)

private def box27686_29_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram829_right.bind (run row27686Orientation.signs 24 0xba81b198b1939873917381739740b3a9b398879398739073a940974097a387a3a9839873a073a34187a375a1a471a341))).map Grid.toRows)
private def box27686_29_gram831_run0 : Option (Grid 12) := box27686_29_gram831_run0Rows.map Grid.ofRows
private theorem box27686_29_gram831_run0_eq : (box27686_29_gram829_right.bind (run row27686Orientation.signs 24 0xba81b198b1939873917381739740b3a9b398879398739073a940974097a387a3a9839873a073a34187a375a1a471a341)) = box27686_29_gram831_run0 := by decide +kernel

private theorem box27686_29_gram831_run : box27686_29_gram829_right.bind (run row27686Orientation.signs 24 0xba81b198b1939873917381739740b3a9b398879398739073a940974097a387a3a9839873a073a34187a375a1a471a341) = box27686_29_gram831_run0 :=
  box27686_29_gram831_run0_eq

private def box27686_29_gram831_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram831_run0 0 0 3 7 (3761456756494) false).map Grid.toRows)
private def box27686_29_gram831_left : Option (Grid 12) := box27686_29_gram831_leftRows.map Grid.ofRows
private theorem box27686_29_gram831_left_eq : splitChild? row27686Orientation.signs box27686_29_gram831_run0 0 0 3 7 (3761456756494) false = box27686_29_gram831_left := by decide +kernel

private def box27686_29_gram831_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram831_run0 0 0 3 7 (3761456756494) true).map Grid.toRows)
private def box27686_29_gram831_right : Option (Grid 12) := box27686_29_gram831_rightRows.map Grid.ofRows
private theorem box27686_29_gram831_right_eq : splitChild? row27686Orientation.signs box27686_29_gram831_run0 0 0 3 7 (3761456756494) true = box27686_29_gram831_right := by decide +kernel

private def box27686_29_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram831_left.bind (run row27686Orientation.signs 32 0xb2535372b562b281b3a9a9b8b19852b6b1a5b375b265ba739873b573b273827391738173b7329740b3a9b7a8b26587a38793a983b5735273ba81b781a34140313270a9409740b7a8b19887939873917381732173a07390735371437170313270))).map Grid.toRows)
private def box27686_29_gram832_run0 : Option (Grid 12) := box27686_29_gram832_run0Rows.map Grid.ofRows
private theorem box27686_29_gram832_run0_eq : (box27686_29_gram831_left.bind (run row27686Orientation.signs 32 0xb2535372b562b281b3a9a9b8b19852b6b1a5b375b265ba739873b573b273827391738173b7329740b3a9b7a8b26587a38793a983b5735273ba81b781a34140313270a9409740b7a8b19887939873917381732173a07390735371437170313270)) = box27686_29_gram832_run0 := by decide +kernel

private def box27686_29_gram832_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram832_run0.bind (run row27686Orientation.signs 16 0xb2535372b562b281b3a9a9b8b19852b6b1a5b375b265ba739873b573b2738273))).map Grid.toRows)
private def box27686_29_gram832_run32 : Option (Grid 12) := box27686_29_gram832_run32Rows.map Grid.ofRows
private theorem box27686_29_gram832_run32_eq : (box27686_29_gram832_run0.bind (run row27686Orientation.signs 16 0xb2535372b562b281b3a9a9b8b19852b6b1a5b375b265ba739873b573b2738273)) = box27686_29_gram832_run32 := by decide +kernel

private theorem box27686_29_gram832_run : box27686_29_gram831_left.bind (run row27686Orientation.signs 48 0xb2535372b562b281b3a9a9b8b19852b6b1a5b375b265ba739873b573b273827391738173b7329740b3a9b7a8b26587a38793a983b5735273ba81b781a34140313270a9409740b7a8b19887939873917381732173a07390735371437170313270) = box27686_29_gram832_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0xb2535372b562b281b3a9a9b8b19852b6b1a5b375b265ba739873b573b273827391738173b7329740b3a9b7a8b26587a38793a983b5735273ba81b781a34140313270a9409740b7a8b19887939873917381732173a07390735371437170313270 box27686_29_gram832_run0_eq (box27686_29_gram832_run32_eq)

def box27686_29_gram832 : Tree 12 := .close 48 0xb2535372b562b281b3a9a9b8b19852b6b1a5b375b265ba739873b573b273827391738173b7329740b3a9b7a8b26587a38793a983b5735273ba81b781a34140313270a9409740b7a8b19887939873917381732173a07390735371437170313270
private theorem box27686_29_gram832_checked : box27686_29_gram832.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram831_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram832_run (by decide +kernel)

private def box27686_29_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram831_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b3a9b7a8b26587a38793a983b5735273ba81b781a3413270a9409740b7a8b198917497a38793a98398738173a0739073a371537143717031))).map Grid.toRows)
private def box27686_29_gram833_run0 : Option (Grid 12) := box27686_29_gram833_run0Rows.map Grid.ofRows
private theorem box27686_29_gram833_run0_eq : (box27686_29_gram831_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b3a9b7a8b26587a38793a983b5735273ba81b781a3413270a9409740b7a8b198917497a38793a98398738173a0739073a371537143717031)) = box27686_29_gram833_run0 := by decide +kernel

private theorem box27686_29_gram833_run : box27686_29_gram831_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b3a9b7a8b26587a38793a983b5735273ba81b781a3413270a9409740b7a8b198917497a38793a98398738173a0739073a371537143717031) = box27686_29_gram833_run0 :=
  box27686_29_gram833_run0_eq

def box27686_29_gram833 : Tree 12 := .close 32 0x52b6b573b273b732b3a9b7a8b26587a38793a983b5735273ba81b781a3413270a9409740b7a8b198917497a38793a98398738173a0739073a371537143717031
private theorem box27686_29_gram833_checked : box27686_29_gram833.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram831_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram833_run (by decide +kernel)

def box27686_29_gram831 : Tree 12 := .split 24 0xba81b198b1939873917381739740b3a9b398879398739073a940974097a387a3a9839873a073a34187a375a1a471a341 3 7 (3761456756494) box27686_29_gram832 box27686_29_gram833
private theorem box27686_29_gram831_checked : box27686_29_gram831.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram829_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram831_run box27686_29_gram831_left_eq box27686_29_gram831_right_eq box27686_29_gram832_checked box27686_29_gram833_checked

def box27686_29_gram829 : Tree 12 := .split 22 0xa94098408091847184a787938493917390738073987197409140403187a3a0739143a471a371437197417031 1 10 (130234901195555) box27686_29_gram830 box27686_29_gram831
private theorem box27686_29_gram829_checked : box27686_29_gram829.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram828_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram829_run box27686_29_gram829_left_eq box27686_29_gram829_right_eq box27686_29_gram830_checked box27686_29_gram831_checked

private def box27686_29_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram828_right.bind (run row27686Orientation.signs 15 0x9273987197409140973140313270a94087a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_29_gram834_run0 : Option (Grid 12) := box27686_29_gram834_run0Rows.map Grid.ofRows
private theorem box27686_29_gram834_run0_eq : (box27686_29_gram828_right.bind (run row27686Orientation.signs 15 0x9273987197409140973140313270a94087a3a0739143a471a37143717031)) = box27686_29_gram834_run0 := by decide +kernel

private theorem box27686_29_gram834_run : box27686_29_gram828_right.bind (run row27686Orientation.signs 15 0x9273987197409140973140313270a94087a3a0739143a471a37143717031) = box27686_29_gram834_run0 :=
  box27686_29_gram834_run0_eq

private def box27686_29_gram834_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram834_run0 0 0 1 10 (130234901195555) false).map Grid.toRows)
private def box27686_29_gram834_left : Option (Grid 12) := box27686_29_gram834_leftRows.map Grid.ofRows
private theorem box27686_29_gram834_left_eq : splitChild? row27686Orientation.signs box27686_29_gram834_run0 0 0 1 10 (130234901195555) false = box27686_29_gram834_left := by decide +kernel

private def box27686_29_gram834_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram834_run0 0 0 1 10 (130234901195555) true).map Grid.toRows)
private def box27686_29_gram834_right : Option (Grid 12) := box27686_29_gram834_rightRows.map Grid.ofRows
private theorem box27686_29_gram834_right_eq : splitChild? row27686Orientation.signs box27686_29_gram834_run0 0 0 1 10 (130234901195555) true = box27686_29_gram834_right := by decide +kernel

private def box27686_29_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram834_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b562b732b781b281b19852b6b175b265b57382738173b7328741b7a8b398b1a5b26598a3b5738173b792b265b573b792ba818471874192a0a9409740b7a8b398b198b26598a392a390a3b573a273527381732173ba81b781847187413270a940b398b198b794917498a390a3b19397838173a073a05170515031a940b39887a390a387938493a9839873a073507398715371a341a940974087a390a3a983a07375a1a471a371a341))).map Grid.toRows)
private def box27686_29_gram835_run0 : Option (Grid 12) := box27686_29_gram835_run0Rows.map Grid.ofRows
private theorem box27686_29_gram835_run0_eq : (box27686_29_gram834_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b562b732b781b281b19852b6b175b265b57382738173b7328741b7a8b398b1a5b26598a3b5738173b792b265b573b792ba818471874192a0a9409740b7a8b398b198b26598a392a390a3b573a273527381732173ba81b781847187413270a940b398b198b794917498a390a3b19397838173a073a05170515031a940b39887a390a387938493a9839873a073507398715371a341a940974087a390a3a983a07375a1a471a371a341)) = box27686_29_gram835_run0 := by decide +kernel

private def box27686_29_gram835_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram835_run0.bind (run row27686Orientation.signs 32 0x52b6b265b573b562b732b781b281b19852b6b175b265b57382738173b7328741b7a8b398b1a5b26598a3b5738173b792b265b573b792ba818471874192a0a9409740b7a8b398b198b26598a392a390a3b573a273527381732173ba81b781847187413270a940b398b198b7949174))).map Grid.toRows)
private def box27686_29_gram835_run32 : Option (Grid 12) := box27686_29_gram835_run32Rows.map Grid.ofRows
private theorem box27686_29_gram835_run32_eq : (box27686_29_gram835_run0.bind (run row27686Orientation.signs 32 0x52b6b265b573b562b732b781b281b19852b6b175b265b57382738173b7328741b7a8b398b1a5b26598a3b5738173b792b265b573b792ba818471874192a0a9409740b7a8b398b198b26598a392a390a3b573a273527381732173ba81b781847187413270a940b398b198b7949174)) = box27686_29_gram835_run32 := by decide +kernel

private def box27686_29_gram835_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram835_run32.bind (run row27686Orientation.signs 23 0x52b6b265b573b562b732b781b281b19852b6b175b265b57382738173b7328741b7a8b398b1a5b26598a3b5738173))).map Grid.toRows)
private def box27686_29_gram835_run64 : Option (Grid 12) := box27686_29_gram835_run64Rows.map Grid.ofRows
private theorem box27686_29_gram835_run64_eq : (box27686_29_gram835_run32.bind (run row27686Orientation.signs 23 0x52b6b265b573b562b732b781b281b19852b6b175b265b57382738173b7328741b7a8b398b1a5b26598a3b5738173)) = box27686_29_gram835_run64 := by decide +kernel

private theorem box27686_29_gram835_run : box27686_29_gram834_left.bind (run row27686Orientation.signs 87 0x52b6b265b573b562b732b781b281b19852b6b175b265b57382738173b7328741b7a8b398b1a5b26598a3b5738173b792b265b573b792ba818471874192a0a9409740b7a8b398b198b26598a392a390a3b573a273527381732173ba81b781847187413270a940b398b198b794917498a390a3b19397838173a073a05170515031a940b39887a390a387938493a9839873a073507398715371a341a940974087a390a3a983a07375a1a471a371a341) = box27686_29_gram835_run64 :=
  run_from_eq row27686Orientation.signs 32 55 0x52b6b265b573b562b732b781b281b19852b6b175b265b57382738173b7328741b7a8b398b1a5b26598a3b5738173b792b265b573b792ba818471874192a0a9409740b7a8b398b198b26598a392a390a3b573a273527381732173ba81b781847187413270a940b398b198b794917498a390a3b19397838173a073a05170515031a940b39887a390a387938493a9839873a073507398715371a341a940974087a390a3a983a07375a1a471a371a341 box27686_29_gram835_run0_eq (run_from_eq row27686Orientation.signs 32 23 0x52b6b265b573b562b732b781b281b19852b6b175b265b57382738173b7328741b7a8b398b1a5b26598a3b5738173b792b265b573b792ba818471874192a0a9409740b7a8b398b198b26598a392a390a3b573a273527381732173ba81b781847187413270a940b398b198b7949174 box27686_29_gram835_run32_eq (box27686_29_gram835_run64_eq))

def box27686_29_gram835 : Tree 12 := .close 87 0x52b6b265b573b562b732b781b281b19852b6b175b265b57382738173b7328741b7a8b398b1a5b26598a3b5738173b792b265b573b792ba818471874192a0a9409740b7a8b398b198b26598a392a390a3b573a273527381732173ba81b781847187413270a940b398b198b794917498a390a3b19397838173a073a05170515031a940b39887a390a387938493a9839873a073507398715371a341a940974087a390a3a983a07375a1a471a371a341
private theorem box27686_29_gram835_checked : box27686_29_gram835.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram834_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram835_run (by decide +kernel)

private def box27686_29_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram834_right.bind (run row27686Orientation.signs 11 0xa9409840847184a787a38493a341807387a175a1a471))).map Grid.toRows)
private def box27686_29_gram836_run0 : Option (Grid 12) := box27686_29_gram836_run0Rows.map Grid.ofRows
private theorem box27686_29_gram836_run0_eq : (box27686_29_gram834_right.bind (run row27686Orientation.signs 11 0xa9409840847184a787a38493a341807387a175a1a471)) = box27686_29_gram836_run0 := by decide +kernel

private theorem box27686_29_gram836_run : box27686_29_gram834_right.bind (run row27686Orientation.signs 11 0xa9409840847184a787a38493a341807387a175a1a471) = box27686_29_gram836_run0 :=
  box27686_29_gram836_run0_eq

private def box27686_29_gram836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram836_run0 0 0 3 7 (3761456756494) false).map Grid.toRows)
private def box27686_29_gram836_left : Option (Grid 12) := box27686_29_gram836_leftRows.map Grid.ofRows
private theorem box27686_29_gram836_left_eq : splitChild? row27686Orientation.signs box27686_29_gram836_run0 0 0 3 7 (3761456756494) false = box27686_29_gram836_left := by decide +kernel

private def box27686_29_gram836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram836_run0 0 0 3 7 (3761456756494) true).map Grid.toRows)
private def box27686_29_gram836_right : Option (Grid 12) := box27686_29_gram836_rightRows.map Grid.ofRows
private theorem box27686_29_gram836_right_eq : splitChild? row27686Orientation.signs box27686_29_gram836_run0 0 0 3 7 (3761456756494) true = box27686_29_gram836_right := by decide +kernel

private def box27686_29_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram836_left.bind (run row27686Orientation.signs 12 0xb783b398879398734031a940974087a3a073a37143717031))).map Grid.toRows)
private def box27686_29_gram837_run0 : Option (Grid 12) := box27686_29_gram837_run0Rows.map Grid.ofRows
private theorem box27686_29_gram837_run0_eq : (box27686_29_gram836_left.bind (run row27686Orientation.signs 12 0xb783b398879398734031a940974087a3a073a37143717031)) = box27686_29_gram837_run0 := by decide +kernel

private theorem box27686_29_gram837_run : box27686_29_gram836_left.bind (run row27686Orientation.signs 12 0xb783b398879398734031a940974087a3a073a37143717031) = box27686_29_gram837_run0 :=
  box27686_29_gram837_run0_eq

private def box27686_29_gram837_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram837_run0 0 0 1 7 (-102453057852049) false).map Grid.toRows)
private def box27686_29_gram837_left : Option (Grid 12) := box27686_29_gram837_leftRows.map Grid.ofRows
private theorem box27686_29_gram837_left_eq : splitChild? row27686Orientation.signs box27686_29_gram837_run0 0 0 1 7 (-102453057852049) false = box27686_29_gram837_left := by decide +kernel

private def box27686_29_gram837_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram837_run0 0 0 1 7 (-102453057852049) true).map Grid.toRows)
private def box27686_29_gram837_right : Option (Grid 12) := box27686_29_gram837_rightRows.map Grid.ofRows
private theorem box27686_29_gram837_right_eq : splitChild? row27686Orientation.signs box27686_29_gram837_run0 0 0 1 7 (-102453057852049) true = box27686_29_gram837_right := by decide +kernel

private def box27686_29_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram837_left.bind (run row27686Orientation.signs 11 0x93a89873a940974087a390a3a983a073a471a3717031))).map Grid.toRows)
private def box27686_29_gram838_run0 : Option (Grid 12) := box27686_29_gram838_run0Rows.map Grid.ofRows
private theorem box27686_29_gram838_run0_eq : (box27686_29_gram837_left.bind (run row27686Orientation.signs 11 0x93a89873a940974087a390a3a983a073a471a3717031)) = box27686_29_gram838_run0 := by decide +kernel

private theorem box27686_29_gram838_run : box27686_29_gram837_left.bind (run row27686Orientation.signs 11 0x93a89873a940974087a390a3a983a073a471a3717031) = box27686_29_gram838_run0 :=
  box27686_29_gram838_run0_eq

def box27686_29_gram838 : Tree 12 := .close 11 0x93a89873a940974087a390a3a983a073a471a3717031
private theorem box27686_29_gram838_checked : box27686_29_gram838.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram837_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram838_run (by decide +kernel)

private def box27686_29_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram837_right.bind (run row27686Orientation.signs 29 0x845185b995b8b5989873b573957385739571857154715371874197409140b79497a387a395a390a38493a9838173a073914375a1a37143717031))).map Grid.toRows)
private def box27686_29_gram839_run0 : Option (Grid 12) := box27686_29_gram839_run0Rows.map Grid.ofRows
private theorem box27686_29_gram839_run0_eq : (box27686_29_gram837_right.bind (run row27686Orientation.signs 29 0x845185b995b8b5989873b573957385739571857154715371874197409140b79497a387a395a390a38493a9838173a073914375a1a37143717031)) = box27686_29_gram839_run0 := by decide +kernel

private theorem box27686_29_gram839_run : box27686_29_gram837_right.bind (run row27686Orientation.signs 29 0x845185b995b8b5989873b573957385739571857154715371874197409140b79497a387a395a390a38493a9838173a073914375a1a37143717031) = box27686_29_gram839_run0 :=
  box27686_29_gram839_run0_eq

def box27686_29_gram839 : Tree 12 := .close 29 0x845185b995b8b5989873b573957385739571857154715371874197409140b79497a387a395a390a38493a9838173a073914375a1a37143717031
private theorem box27686_29_gram839_checked : box27686_29_gram839.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram837_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram839_run (by decide +kernel)

def box27686_29_gram837 : Tree 12 := .split 12 0xb783b398879398734031a940974087a3a073a37143717031 1 7 (-102453057852049) box27686_29_gram838 box27686_29_gram839
private theorem box27686_29_gram837_checked : box27686_29_gram837.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram836_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram837_run box27686_29_gram837_left_eq box27686_29_gram837_right_eq box27686_29_gram838_checked box27686_29_gram839_checked

private def box27686_29_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram836_right.bind (run row27686Orientation.signs 32 0x52b6b573b732b7a8b2a8ba32b265b573b732b7a8b265b5738273b792ba81b198b2658793b193b573917392a09740b39890a3b7839873a9409740b398b79497a387a392a390a38793a9839873a2735273a34140313270a940974087a390a3a983a073a371537143717031))).map Grid.toRows)
private def box27686_29_gram840_run0 : Option (Grid 12) := box27686_29_gram840_run0Rows.map Grid.ofRows
private theorem box27686_29_gram840_run0_eq : (box27686_29_gram836_right.bind (run row27686Orientation.signs 32 0x52b6b573b732b7a8b2a8ba32b265b573b732b7a8b265b5738273b792ba81b198b2658793b193b573917392a09740b39890a3b7839873a9409740b398b79497a387a392a390a38793a9839873a2735273a34140313270a940974087a390a3a983a073a371537143717031)) = box27686_29_gram840_run0 := by decide +kernel

private def box27686_29_gram840_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram840_run0.bind (run row27686Orientation.signs 21 0x52b6b573b732b7a8b2a8ba32b265b573b732b7a8b265b5738273b792ba81b198b2658793b193b5739173))).map Grid.toRows)
private def box27686_29_gram840_run32 : Option (Grid 12) := box27686_29_gram840_run32Rows.map Grid.ofRows
private theorem box27686_29_gram840_run32_eq : (box27686_29_gram840_run0.bind (run row27686Orientation.signs 21 0x52b6b573b732b7a8b2a8ba32b265b573b732b7a8b265b5738273b792ba81b198b2658793b193b5739173)) = box27686_29_gram840_run32 := by decide +kernel

private theorem box27686_29_gram840_run : box27686_29_gram836_right.bind (run row27686Orientation.signs 53 0x52b6b573b732b7a8b2a8ba32b265b573b732b7a8b265b5738273b792ba81b198b2658793b193b573917392a09740b39890a3b7839873a9409740b398b79497a387a392a390a38793a9839873a2735273a34140313270a940974087a390a3a983a073a371537143717031) = box27686_29_gram840_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x52b6b573b732b7a8b2a8ba32b265b573b732b7a8b265b5738273b792ba81b198b2658793b193b573917392a09740b39890a3b7839873a9409740b398b79497a387a392a390a38793a9839873a2735273a34140313270a940974087a390a3a983a073a371537143717031 box27686_29_gram840_run0_eq (box27686_29_gram840_run32_eq)

def box27686_29_gram840 : Tree 12 := .close 53 0x52b6b573b732b7a8b2a8ba32b265b573b732b7a8b265b5738273b792ba81b198b2658793b193b573917392a09740b39890a3b7839873a9409740b398b79497a387a392a390a38793a9839873a2735273a34140313270a940974087a390a3a983a073a371537143717031
private theorem box27686_29_gram840_checked : box27686_29_gram840.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram836_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram840_run (by decide +kernel)

def box27686_29_gram836 : Tree 12 := .split 11 0xa9409840847184a787a38493a341807387a175a1a471 3 7 (3761456756494) box27686_29_gram837 box27686_29_gram840
private theorem box27686_29_gram836_checked : box27686_29_gram836.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram834_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram836_run box27686_29_gram836_left_eq box27686_29_gram836_right_eq box27686_29_gram837_checked box27686_29_gram840_checked

def box27686_29_gram834 : Tree 12 := .split 15 0x9273987197409140973140313270a94087a3a0739143a471a37143717031 1 10 (130234901195555) box27686_29_gram835 box27686_29_gram836
private theorem box27686_29_gram834_checked : box27686_29_gram834.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram828_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram834_run box27686_29_gram834_left_eq box27686_29_gram834_right_eq box27686_29_gram835_checked box27686_29_gram836_checked

def box27686_29_gram828 : Tree 12 := .split 1 0x9173 1 7 (-108078129635757) box27686_29_gram829 box27686_29_gram834
private theorem box27686_29_gram828_checked : box27686_29_gram828.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram827_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram828_run box27686_29_gram828_left_eq box27686_29_gram828_right_eq box27686_29_gram829_checked box27686_29_gram834_checked

private def box27686_29_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram827_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_29_gram841_run0 : Option (Grid 12) := box27686_29_gram841_run0Rows.map Grid.ofRows
private theorem box27686_29_gram841_run0_eq : (box27686_29_gram827_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_29_gram841_run0 := by decide +kernel

private theorem box27686_29_gram841_run : box27686_29_gram827_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_29_gram841_run0 :=
  box27686_29_gram841_run0_eq

private def box27686_29_gram841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram841_run0 0 0 1 7 (-108078129635757) false).map Grid.toRows)
private def box27686_29_gram841_left : Option (Grid 12) := box27686_29_gram841_leftRows.map Grid.ofRows
private theorem box27686_29_gram841_left_eq : splitChild? row27686Orientation.signs box27686_29_gram841_run0 0 0 1 7 (-108078129635757) false = box27686_29_gram841_left := by decide +kernel

private def box27686_29_gram841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram841_run0 0 0 1 7 (-108078129635757) true).map Grid.toRows)
private def box27686_29_gram841_right : Option (Grid 12) := box27686_29_gram841_rightRows.map Grid.ofRows
private theorem box27686_29_gram841_right_eq : splitChild? row27686Orientation.signs box27686_29_gram841_run0 0 0 1 7 (-108078129635757) true = box27686_29_gram841_right := by decide +kernel

private def box27686_29_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram841_left.bind (run row27686Orientation.signs 17 0x9073984084a78793849380739871974087a3a341403150739143a471437197417031))).map Grid.toRows)
private def box27686_29_gram842_run0 : Option (Grid 12) := box27686_29_gram842_run0Rows.map Grid.ofRows
private theorem box27686_29_gram842_run0_eq : (box27686_29_gram841_left.bind (run row27686Orientation.signs 17 0x9073984084a78793849380739871974087a3a341403150739143a471437197417031)) = box27686_29_gram842_run0 := by decide +kernel

private theorem box27686_29_gram842_run : box27686_29_gram841_left.bind (run row27686Orientation.signs 17 0x9073984084a78793849380739871974087a3a341403150739143a471437197417031) = box27686_29_gram842_run0 :=
  box27686_29_gram842_run0_eq

private def box27686_29_gram842_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram842_run0 0 0 1 10 (130234901195555) false).map Grid.toRows)
private def box27686_29_gram842_left : Option (Grid 12) := box27686_29_gram842_leftRows.map Grid.ofRows
private theorem box27686_29_gram842_left_eq : splitChild? row27686Orientation.signs box27686_29_gram842_run0 0 0 1 10 (130234901195555) false = box27686_29_gram842_left := by decide +kernel

private def box27686_29_gram842_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram842_run0 0 0 1 10 (130234901195555) true).map Grid.toRows)
private def box27686_29_gram842_right : Option (Grid 12) := box27686_29_gram842_rightRows.map Grid.ofRows
private theorem box27686_29_gram842_right_eq : splitChild? row27686Orientation.signs box27686_29_gram842_run0 0 0 1 10 (130234901195555) true = box27686_29_gram842_right := by decide +kernel

private def box27686_29_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram842_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a341))).map Grid.toRows)
private def box27686_29_gram843_run0 : Option (Grid 12) := box27686_29_gram843_run0Rows.map Grid.ofRows
private theorem box27686_29_gram843_run0_eq : (box27686_29_gram842_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a341)) = box27686_29_gram843_run0 := by decide +kernel

private theorem box27686_29_gram843_run : box27686_29_gram842_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a341) = box27686_29_gram843_run0 :=
  box27686_29_gram843_run0_eq

def box27686_29_gram843 : Tree 12 := .close 5 0xa094a983a073a471a341
private theorem box27686_29_gram843_checked : box27686_29_gram843.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram842_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram843_run (by decide +kernel)

private def box27686_29_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram842_right.bind (run row27686Orientation.signs 13 0x93a898a3a9839873a341a490a94087a3a983a073a471a051a341))).map Grid.toRows)
private def box27686_29_gram844_run0 : Option (Grid 12) := box27686_29_gram844_run0Rows.map Grid.ofRows
private theorem box27686_29_gram844_run0_eq : (box27686_29_gram842_right.bind (run row27686Orientation.signs 13 0x93a898a3a9839873a341a490a94087a3a983a073a471a051a341)) = box27686_29_gram844_run0 := by decide +kernel

private theorem box27686_29_gram844_run : box27686_29_gram842_right.bind (run row27686Orientation.signs 13 0x93a898a3a9839873a341a490a94087a3a983a073a471a051a341) = box27686_29_gram844_run0 :=
  box27686_29_gram844_run0_eq

def box27686_29_gram844 : Tree 12 := .close 13 0x93a898a3a9839873a341a490a94087a3a983a073a471a051a341
private theorem box27686_29_gram844_checked : box27686_29_gram844.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram842_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram844_run (by decide +kernel)

def box27686_29_gram842 : Tree 12 := .split 17 0x9073984084a78793849380739871974087a3a341403150739143a471437197417031 1 10 (130234901195555) box27686_29_gram843 box27686_29_gram844
private theorem box27686_29_gram842_checked : box27686_29_gram842.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram841_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram842_run box27686_29_gram842_left_eq box27686_29_gram842_right_eq box27686_29_gram843_checked box27686_29_gram844_checked

private def box27686_29_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram841_right.bind (run row27686Orientation.signs 22 0x8493984084938471984084a7879384939073807398719740914087a3a34140319143a471a371437197417031))).map Grid.toRows)
private def box27686_29_gram845_run0 : Option (Grid 12) := box27686_29_gram845_run0Rows.map Grid.ofRows
private theorem box27686_29_gram845_run0_eq : (box27686_29_gram841_right.bind (run row27686Orientation.signs 22 0x8493984084938471984084a7879384939073807398719740914087a3a34140319143a471a371437197417031)) = box27686_29_gram845_run0 := by decide +kernel

private theorem box27686_29_gram845_run : box27686_29_gram841_right.bind (run row27686Orientation.signs 22 0x8493984084938471984084a7879384939073807398719740914087a3a34140319143a471a371437197417031) = box27686_29_gram845_run0 :=
  box27686_29_gram845_run0_eq

private def box27686_29_gram845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram845_run0 0 0 1 10 (130234901195555) false).map Grid.toRows)
private def box27686_29_gram845_left : Option (Grid 12) := box27686_29_gram845_leftRows.map Grid.ofRows
private theorem box27686_29_gram845_left_eq : splitChild? row27686Orientation.signs box27686_29_gram845_run0 0 0 1 10 (130234901195555) false = box27686_29_gram845_left := by decide +kernel

private def box27686_29_gram845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram845_run0 0 0 1 10 (130234901195555) true).map Grid.toRows)
private def box27686_29_gram845_right : Option (Grid 12) := box27686_29_gram845_rightRows.map Grid.ofRows
private theorem box27686_29_gram845_right_eq : splitChild? row27686Orientation.signs box27686_29_gram845_run0 0 0 1 10 (130234901195555) true = box27686_29_gram845_right := by decide +kernel

private def box27686_29_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram845_left.bind (run row27686Orientation.signs 32 0x40a840a7a094a98380737051a34187a084a0a49050a990a480a450a4a09490a3a98398739573a0738073a341a490a940957487a3a983a07375a1a471a371a341))).map Grid.toRows)
private def box27686_29_gram846_run0 : Option (Grid 12) := box27686_29_gram846_run0Rows.map Grid.ofRows
private theorem box27686_29_gram846_run0_eq : (box27686_29_gram845_left.bind (run row27686Orientation.signs 32 0x40a840a7a094a98380737051a34187a084a0a49050a990a480a450a4a09490a3a98398739573a0738073a341a490a940957487a3a983a07375a1a471a371a341)) = box27686_29_gram846_run0 := by decide +kernel

private theorem box27686_29_gram846_run : box27686_29_gram845_left.bind (run row27686Orientation.signs 32 0x40a840a7a094a98380737051a34187a084a0a49050a990a480a450a4a09490a3a98398739573a0738073a341a490a940957487a3a983a07375a1a471a371a341) = box27686_29_gram846_run0 :=
  box27686_29_gram846_run0_eq

def box27686_29_gram846 : Tree 12 := .close 32 0x40a840a7a094a98380737051a34187a084a0a49050a990a480a450a4a09490a3a98398739573a0738073a341a490a940957487a3a983a07375a1a471a371a341
private theorem box27686_29_gram846_checked : box27686_29_gram846.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram845_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram846_run (by decide +kernel)

private def box27686_29_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram845_right.bind (run row27686Orientation.signs 4 0x87a3a34175a1a471))).map Grid.toRows)
private def box27686_29_gram847_run0 : Option (Grid 12) := box27686_29_gram847_run0Rows.map Grid.ofRows
private theorem box27686_29_gram847_run0_eq : (box27686_29_gram845_right.bind (run row27686Orientation.signs 4 0x87a3a34175a1a471)) = box27686_29_gram847_run0 := by decide +kernel

private theorem box27686_29_gram847_run : box27686_29_gram845_right.bind (run row27686Orientation.signs 4 0x87a3a34175a1a471) = box27686_29_gram847_run0 :=
  box27686_29_gram847_run0_eq

private def box27686_29_gram847_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram847_run0 0 0 3 7 (15508197612838) false).map Grid.toRows)
private def box27686_29_gram847_left : Option (Grid 12) := box27686_29_gram847_leftRows.map Grid.ofRows
private theorem box27686_29_gram847_left_eq : splitChild? row27686Orientation.signs box27686_29_gram847_run0 0 0 3 7 (15508197612838) false = box27686_29_gram847_left := by decide +kernel

private def box27686_29_gram847_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram847_run0 0 0 3 7 (15508197612838) true).map Grid.toRows)
private def box27686_29_gram847_right : Option (Grid 12) := box27686_29_gram847_rightRows.map Grid.ofRows
private theorem box27686_29_gram847_right_eq : splitChild? row27686Orientation.signs box27686_29_gram847_run0 0 0 3 7 (15508197612838) true = box27686_29_gram847_right := by decide +kernel

private def box27686_29_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram847_left.bind (run row27686Orientation.signs 32 0xa15252b6b573b273b732b781b7a8b398b26587939873b573ba81b7819740b398b198b79497a387a3b193a9839873a2735273917381732173a34140313270a9409740b39887a387939873a0739073a371537143717031))).map Grid.toRows)
private def box27686_29_gram848_run0 : Option (Grid 12) := box27686_29_gram848_run0Rows.map Grid.ofRows
private theorem box27686_29_gram848_run0_eq : (box27686_29_gram847_left.bind (run row27686Orientation.signs 32 0xa15252b6b573b273b732b781b7a8b398b26587939873b573ba81b7819740b398b198b79497a387a3b193a9839873a2735273917381732173a34140313270a9409740b39887a387939873a0739073a371537143717031)) = box27686_29_gram848_run0 := by decide +kernel

private def box27686_29_gram848_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram848_run0.bind (run row27686Orientation.signs 11 0xa15252b6b573b273b732b781b7a8b398b26587939873))).map Grid.toRows)
private def box27686_29_gram848_run32 : Option (Grid 12) := box27686_29_gram848_run32Rows.map Grid.ofRows
private theorem box27686_29_gram848_run32_eq : (box27686_29_gram848_run0.bind (run row27686Orientation.signs 11 0xa15252b6b573b273b732b781b7a8b398b26587939873)) = box27686_29_gram848_run32 := by decide +kernel

private theorem box27686_29_gram848_run : box27686_29_gram847_left.bind (run row27686Orientation.signs 43 0xa15252b6b573b273b732b781b7a8b398b26587939873b573ba81b7819740b398b198b79497a387a3b193a9839873a2735273917381732173a34140313270a9409740b39887a387939873a0739073a371537143717031) = box27686_29_gram848_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xa15252b6b573b273b732b781b7a8b398b26587939873b573ba81b7819740b398b198b79497a387a3b193a9839873a2735273917381732173a34140313270a9409740b39887a387939873a0739073a371537143717031 box27686_29_gram848_run0_eq (box27686_29_gram848_run32_eq)

def box27686_29_gram848 : Tree 12 := .close 43 0xa15252b6b573b273b732b781b7a8b398b26587939873b573ba81b7819740b398b198b79497a387a3b193a9839873a2735273917381732173a34140313270a9409740b39887a387939873a0739073a371537143717031
private theorem box27686_29_gram848_checked : box27686_29_gram848.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram847_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram848_run (by decide +kernel)

private def box27686_29_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram847_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b7a8b398b198879398738173ba819740b198917498a397a387a3b193a9839873527391738173a34140313270a9409740b39887a387939873a073a371537143717031))).map Grid.toRows)
private def box27686_29_gram849_run0 : Option (Grid 12) := box27686_29_gram849_run0Rows.map Grid.ofRows
private theorem box27686_29_gram849_run0_eq : (box27686_29_gram847_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b7a8b398b198879398738173ba819740b198917498a397a387a3b193a9839873527391738173a34140313270a9409740b39887a387939873a073a371537143717031)) = box27686_29_gram849_run0 := by decide +kernel

private def box27686_29_gram849_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram849_run0.bind (run row27686Orientation.signs 6 0x52b6b265b573b273b781b7a8))).map Grid.toRows)
private def box27686_29_gram849_run32 : Option (Grid 12) := box27686_29_gram849_run32Rows.map Grid.ofRows
private theorem box27686_29_gram849_run32_eq : (box27686_29_gram849_run0.bind (run row27686Orientation.signs 6 0x52b6b265b573b273b781b7a8)) = box27686_29_gram849_run32 := by decide +kernel

private theorem box27686_29_gram849_run : box27686_29_gram847_right.bind (run row27686Orientation.signs 38 0x52b6b265b573b273b781b7a8b398b198879398738173ba819740b198917498a397a387a3b193a9839873527391738173a34140313270a9409740b39887a387939873a073a371537143717031) = box27686_29_gram849_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x52b6b265b573b273b781b7a8b398b198879398738173ba819740b198917498a397a387a3b193a9839873527391738173a34140313270a9409740b39887a387939873a073a371537143717031 box27686_29_gram849_run0_eq (box27686_29_gram849_run32_eq)

def box27686_29_gram849 : Tree 12 := .close 38 0x52b6b265b573b273b781b7a8b398b198879398738173ba819740b198917498a397a387a3b193a9839873527391738173a34140313270a9409740b39887a387939873a073a371537143717031
private theorem box27686_29_gram849_checked : box27686_29_gram849.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram847_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram849_run (by decide +kernel)

def box27686_29_gram847 : Tree 12 := .split 4 0x87a3a34175a1a471 3 7 (15508197612838) box27686_29_gram848 box27686_29_gram849
private theorem box27686_29_gram847_checked : box27686_29_gram847.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram845_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram847_run box27686_29_gram847_left_eq box27686_29_gram847_right_eq box27686_29_gram848_checked box27686_29_gram849_checked

def box27686_29_gram845 : Tree 12 := .split 22 0x8493984084938471984084a7879384939073807398719740914087a3a34140319143a471a371437197417031 1 10 (130234901195555) box27686_29_gram846 box27686_29_gram847
private theorem box27686_29_gram845_checked : box27686_29_gram845.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram841_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram845_run box27686_29_gram845_left_eq box27686_29_gram845_right_eq box27686_29_gram846_checked box27686_29_gram847_checked

def box27686_29_gram841 : Tree 12 := .split 1 0x9173 1 7 (-108078129635757) box27686_29_gram842 box27686_29_gram845
private theorem box27686_29_gram841_checked : box27686_29_gram841.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram827_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram841_run box27686_29_gram841_left_eq box27686_29_gram841_right_eq box27686_29_gram842_checked box27686_29_gram845_checked

def box27686_29_gram827 : Tree 12 := .split 1 0xa941 3 7 (9634827184666) box27686_29_gram828 box27686_29_gram841
theorem box27686_29_gram827_checked : box27686_29_gram827.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram826_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram827_run box27686_29_gram827_left_eq box27686_29_gram827_right_eq box27686_29_gram828_checked box27686_29_gram841_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
