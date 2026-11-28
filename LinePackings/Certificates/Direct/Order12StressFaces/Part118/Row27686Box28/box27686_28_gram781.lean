module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram780_left.bind (run row27686Orientation.signs 1 0xa941))).map Grid.toRows)
private def box27686_28_gram781_run0 : Option (Grid 12) := box27686_28_gram781_run0Rows.map Grid.ofRows
private theorem box27686_28_gram781_run0_eq : (box27686_28_gram780_left.bind (run row27686Orientation.signs 1 0xa941)) = box27686_28_gram781_run0 := by decide +kernel

private theorem box27686_28_gram781_run : box27686_28_gram780_left.bind (run row27686Orientation.signs 1 0xa941) = box27686_28_gram781_run0 :=
  box27686_28_gram781_run0_eq

private def box27686_28_gram781_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram781_run0 0 0 3 7 (9193845359897) false).map Grid.toRows)
private def box27686_28_gram781_left : Option (Grid 12) := box27686_28_gram781_leftRows.map Grid.ofRows
private theorem box27686_28_gram781_left_eq : splitChild? row27686Orientation.signs box27686_28_gram781_run0 0 0 3 7 (9193845359897) false = box27686_28_gram781_left := by decide +kernel

private def box27686_28_gram781_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram781_run0 0 0 3 7 (9193845359897) true).map Grid.toRows)
private def box27686_28_gram781_right : Option (Grid 12) := box27686_28_gram781_rightRows.map Grid.ofRows
private theorem box27686_28_gram781_right_eq : splitChild? row27686Orientation.signs box27686_28_gram781_run0 0 0 3 7 (9193845359897) true = box27686_28_gram781_right := by decide +kernel

private def box27686_28_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram781_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_28_gram782_run0 : Option (Grid 12) := box27686_28_gram782_run0Rows.map Grid.ofRows
private theorem box27686_28_gram782_run0_eq : (box27686_28_gram781_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_28_gram782_run0 := by decide +kernel

private theorem box27686_28_gram782_run : box27686_28_gram781_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_28_gram782_run0 :=
  box27686_28_gram782_run0_eq

private def box27686_28_gram782_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram782_run0 0 0 1 7 (-107688636678230) false).map Grid.toRows)
private def box27686_28_gram782_left : Option (Grid 12) := box27686_28_gram782_leftRows.map Grid.ofRows
private theorem box27686_28_gram782_left_eq : splitChild? row27686Orientation.signs box27686_28_gram782_run0 0 0 1 7 (-107688636678230) false = box27686_28_gram782_left := by decide +kernel

private def box27686_28_gram782_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram782_run0 0 0 1 7 (-107688636678230) true).map Grid.toRows)
private def box27686_28_gram782_right : Option (Grid 12) := box27686_28_gram782_rightRows.map Grid.ofRows
private theorem box27686_28_gram782_right_eq : splitChild? row27686Orientation.signs box27686_28_gram782_run0 0 0 1 7 (-107688636678230) true = box27686_28_gram782_right := by decide +kernel

private def box27686_28_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram782_left.bind (run row27686Orientation.signs 20 0x879398408493847184a78793907380738091987197409140403187a39143a471a371437197417031))).map Grid.toRows)
private def box27686_28_gram783_run0 : Option (Grid 12) := box27686_28_gram783_run0Rows.map Grid.ofRows
private theorem box27686_28_gram783_run0_eq : (box27686_28_gram782_left.bind (run row27686Orientation.signs 20 0x879398408493847184a78793907380738091987197409140403187a39143a471a371437197417031)) = box27686_28_gram783_run0 := by decide +kernel

private theorem box27686_28_gram783_run : box27686_28_gram782_left.bind (run row27686Orientation.signs 20 0x879398408493847184a78793907380738091987197409140403187a39143a471a371437197417031) = box27686_28_gram783_run0 :=
  box27686_28_gram783_run0_eq

private def box27686_28_gram783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram783_run0 0 0 1 10 (129970111187522) false).map Grid.toRows)
private def box27686_28_gram783_left : Option (Grid 12) := box27686_28_gram783_leftRows.map Grid.ofRows
private theorem box27686_28_gram783_left_eq : splitChild? row27686Orientation.signs box27686_28_gram783_run0 0 0 1 10 (129970111187522) false = box27686_28_gram783_left := by decide +kernel

private def box27686_28_gram783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram783_run0 0 0 1 10 (129970111187522) true).map Grid.toRows)
private def box27686_28_gram783_right : Option (Grid 12) := box27686_28_gram783_rightRows.map Grid.ofRows
private theorem box27686_28_gram783_right_eq : splitChild? row27686Orientation.signs box27686_28_gram783_run0 0 0 1 10 (129970111187522) true = box27686_28_gram783_right := by decide +kernel

private def box27686_28_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram783_left.bind (run row27686Orientation.signs 14 0xa083a073a341a490a370a94080a790a4a094a983a073a471a371a341))).map Grid.toRows)
private def box27686_28_gram784_run0 : Option (Grid 12) := box27686_28_gram784_run0Rows.map Grid.ofRows
private theorem box27686_28_gram784_run0_eq : (box27686_28_gram783_left.bind (run row27686Orientation.signs 14 0xa083a073a341a490a370a94080a790a4a094a983a073a471a371a341)) = box27686_28_gram784_run0 := by decide +kernel

private theorem box27686_28_gram784_run : box27686_28_gram783_left.bind (run row27686Orientation.signs 14 0xa083a073a341a490a370a94080a790a4a094a983a073a471a371a341) = box27686_28_gram784_run0 :=
  box27686_28_gram784_run0_eq

def box27686_28_gram784 : Tree 12 := .close 14 0xa083a073a341a490a370a94080a790a4a094a983a073a471a371a341
private theorem box27686_28_gram784_checked : box27686_28_gram784.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram783_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram784_run (by decide +kernel)

private def box27686_28_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram783_right.bind (run row27686Orientation.signs 19 0xb193b3a9b39887939873a9409740b79497a387a3a9839873a341a041a94075a1a471a051a041))).map Grid.toRows)
private def box27686_28_gram785_run0 : Option (Grid 12) := box27686_28_gram785_run0Rows.map Grid.ofRows
private theorem box27686_28_gram785_run0_eq : (box27686_28_gram783_right.bind (run row27686Orientation.signs 19 0xb193b3a9b39887939873a9409740b79497a387a3a9839873a341a041a94075a1a471a051a041)) = box27686_28_gram785_run0 := by decide +kernel

private theorem box27686_28_gram785_run : box27686_28_gram783_right.bind (run row27686Orientation.signs 19 0xb193b3a9b39887939873a9409740b79497a387a3a9839873a341a041a94075a1a471a051a041) = box27686_28_gram785_run0 :=
  box27686_28_gram785_run0_eq

private def box27686_28_gram785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram785_run0 0 0 3 7 (3312937759040) false).map Grid.toRows)
private def box27686_28_gram785_left : Option (Grid 12) := box27686_28_gram785_leftRows.map Grid.ofRows
private theorem box27686_28_gram785_left_eq : splitChild? row27686Orientation.signs box27686_28_gram785_run0 0 0 3 7 (3312937759040) false = box27686_28_gram785_left := by decide +kernel

private def box27686_28_gram785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram785_run0 0 0 3 7 (3312937759040) true).map Grid.toRows)
private def box27686_28_gram785_right : Option (Grid 12) := box27686_28_gram785_rightRows.map Grid.ofRows
private theorem box27686_28_gram785_right_eq : splitChild? row27686Orientation.signs box27686_28_gram785_run0 0 0 3 7 (3312937759040) true = box27686_28_gram785_right := by decide +kernel

private def box27686_28_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram785_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b3a9b7a8b26587a38793a983b5735273ba81b781a3413270a9409740b3a9b198917497a38793a98398738173a0739073a371537143717031))).map Grid.toRows)
private def box27686_28_gram786_run0 : Option (Grid 12) := box27686_28_gram786_run0Rows.map Grid.ofRows
private theorem box27686_28_gram786_run0_eq : (box27686_28_gram785_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b3a9b7a8b26587a38793a983b5735273ba81b781a3413270a9409740b3a9b198917497a38793a98398738173a0739073a371537143717031)) = box27686_28_gram786_run0 := by decide +kernel

private def box27686_28_gram786_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram786_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_28_gram786_run32 : Option (Grid 12) := box27686_28_gram786_run32Rows.map Grid.ofRows
private theorem box27686_28_gram786_run32_eq : (box27686_28_gram786_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_28_gram786_run32 := by decide +kernel

private theorem box27686_28_gram786_run : box27686_28_gram785_left.bind (run row27686Orientation.signs 33 0x52b6b265b573b273b732b3a9b7a8b26587a38793a983b5735273ba81b781a3413270a9409740b3a9b198917497a38793a98398738173a0739073a371537143717031) = box27686_28_gram786_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b265b573b273b732b3a9b7a8b26587a38793a983b5735273ba81b781a3413270a9409740b3a9b198917497a38793a98398738173a0739073a371537143717031 box27686_28_gram786_run0_eq (box27686_28_gram786_run32_eq)

def box27686_28_gram786 : Tree 12 := .close 33 0x52b6b265b573b273b732b3a9b7a8b26587a38793a983b5735273ba81b781a3413270a9409740b3a9b198917497a38793a98398738173a0739073a371537143717031
private theorem box27686_28_gram786_checked : box27686_28_gram786.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram785_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram786_run (by decide +kernel)

private def box27686_28_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram785_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9b7a8b19887a38793a983987352738173ba81a341a4903270a9409740b198917497a387a3a9839873a0739073a371537143717031))).map Grid.toRows)
private def box27686_28_gram787_run0 : Option (Grid 12) := box27686_28_gram787_run0Rows.map Grid.ofRows
private theorem box27686_28_gram787_run0_eq : (box27686_28_gram785_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9b7a8b19887a38793a983987352738173ba81a341a4903270a9409740b198917497a387a3a9839873a0739073a371537143717031)) = box27686_28_gram787_run0 := by decide +kernel

private theorem box27686_28_gram787_run : box27686_28_gram785_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9b7a8b19887a38793a983987352738173ba81a341a4903270a9409740b198917497a387a3a9839873a0739073a371537143717031) = box27686_28_gram787_run0 :=
  box27686_28_gram787_run0_eq

def box27686_28_gram787 : Tree 12 := .close 32 0x52b6b265b573b273b781b3a9b7a8b19887a38793a983987352738173ba81a341a4903270a9409740b198917497a387a3a9839873a0739073a371537143717031
private theorem box27686_28_gram787_checked : box27686_28_gram787.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram785_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram787_run (by decide +kernel)

def box27686_28_gram785 : Tree 12 := .split 19 0xb193b3a9b39887939873a9409740b79497a387a3a9839873a341a041a94075a1a471a051a041 3 7 (3312937759040) box27686_28_gram786 box27686_28_gram787
private theorem box27686_28_gram785_checked : box27686_28_gram785.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram783_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram785_run box27686_28_gram785_left_eq box27686_28_gram785_right_eq box27686_28_gram786_checked box27686_28_gram787_checked

def box27686_28_gram783 : Tree 12 := .split 20 0x879398408493847184a78793907380738091987197409140403187a39143a471a371437197417031 1 10 (129970111187522) box27686_28_gram784 box27686_28_gram785
private theorem box27686_28_gram783_checked : box27686_28_gram783.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram782_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram783_run box27686_28_gram783_left_eq box27686_28_gram783_right_eq box27686_28_gram784_checked box27686_28_gram785_checked

private def box27686_28_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram782_right.bind (run row27686Orientation.signs 10 0x927398319731403132709143a471a37143717031))).map Grid.toRows)
private def box27686_28_gram788_run0 : Option (Grid 12) := box27686_28_gram788_run0Rows.map Grid.ofRows
private theorem box27686_28_gram788_run0_eq : (box27686_28_gram782_right.bind (run row27686Orientation.signs 10 0x927398319731403132709143a471a37143717031)) = box27686_28_gram788_run0 := by decide +kernel

private theorem box27686_28_gram788_run : box27686_28_gram782_right.bind (run row27686Orientation.signs 10 0x927398319731403132709143a471a37143717031) = box27686_28_gram788_run0 :=
  box27686_28_gram788_run0_eq

private def box27686_28_gram788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram788_run0 0 0 1 10 (129970111187522) false).map Grid.toRows)
private def box27686_28_gram788_left : Option (Grid 12) := box27686_28_gram788_leftRows.map Grid.ofRows
private theorem box27686_28_gram788_left_eq : splitChild? row27686Orientation.signs box27686_28_gram788_run0 0 0 1 10 (129970111187522) false = box27686_28_gram788_left := by decide +kernel

private def box27686_28_gram788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram788_run0 0 0 1 10 (129970111187522) true).map Grid.toRows)
private def box27686_28_gram788_right : Option (Grid 12) := box27686_28_gram788_rightRows.map Grid.ofRows
private theorem box27686_28_gram788_right_eq : splitChild? row27686Orientation.signs box27686_28_gram788_run0 0 0 1 10 (129970111187522) true = box27686_28_gram788_right := by decide +kernel

private def box27686_28_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram788_left.bind (run row27686Orientation.signs 32 0xb562b281b19852b6b175b26591749783b573b27382738173b732b7a8b1a5b265b573b792ba3287419740b7a8b398b26598a392a3b573a273527381732173ba81b7818471874192a03270a940b398b198b794917498a390a3b1938173a0738471a05170515031a940b39887a390a387938493a98397839873a27398715371a341a940974087a3a073507375a1a471a371a341))).map Grid.toRows)
private def box27686_28_gram789_run0 : Option (Grid 12) := box27686_28_gram789_run0Rows.map Grid.ofRows
private theorem box27686_28_gram789_run0_eq : (box27686_28_gram788_left.bind (run row27686Orientation.signs 32 0xb562b281b19852b6b175b26591749783b573b27382738173b732b7a8b1a5b265b573b792ba3287419740b7a8b398b26598a392a3b573a273527381732173ba81b7818471874192a03270a940b398b198b794917498a390a3b1938173a0738471a05170515031a940b39887a390a387938493a98397839873a27398715371a341a940974087a3a073507375a1a471a371a341)) = box27686_28_gram789_run0 := by decide +kernel

private def box27686_28_gram789_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram789_run0.bind (run row27686Orientation.signs 32 0xb562b281b19852b6b175b26591749783b573b27382738173b732b7a8b1a5b265b573b792ba3287419740b7a8b398b26598a392a3b573a273527381732173ba81b7818471874192a03270a940b398b198b794))).map Grid.toRows)
private def box27686_28_gram789_run32 : Option (Grid 12) := box27686_28_gram789_run32Rows.map Grid.ofRows
private theorem box27686_28_gram789_run32_eq : (box27686_28_gram789_run0.bind (run row27686Orientation.signs 32 0xb562b281b19852b6b175b26591749783b573b27382738173b732b7a8b1a5b265b573b792ba3287419740b7a8b398b26598a392a3b573a273527381732173ba81b7818471874192a03270a940b398b198b794)) = box27686_28_gram789_run32 := by decide +kernel

private def box27686_28_gram789_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram789_run32.bind (run row27686Orientation.signs 9 0xb562b281b19852b6b175b26591749783b573))).map Grid.toRows)
private def box27686_28_gram789_run64 : Option (Grid 12) := box27686_28_gram789_run64Rows.map Grid.ofRows
private theorem box27686_28_gram789_run64_eq : (box27686_28_gram789_run32.bind (run row27686Orientation.signs 9 0xb562b281b19852b6b175b26591749783b573)) = box27686_28_gram789_run64 := by decide +kernel

private theorem box27686_28_gram789_run : box27686_28_gram788_left.bind (run row27686Orientation.signs 73 0xb562b281b19852b6b175b26591749783b573b27382738173b732b7a8b1a5b265b573b792ba3287419740b7a8b398b26598a392a3b573a273527381732173ba81b7818471874192a03270a940b398b198b794917498a390a3b1938173a0738471a05170515031a940b39887a390a387938493a98397839873a27398715371a341a940974087a3a073507375a1a471a371a341) = box27686_28_gram789_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0xb562b281b19852b6b175b26591749783b573b27382738173b732b7a8b1a5b265b573b792ba3287419740b7a8b398b26598a392a3b573a273527381732173ba81b7818471874192a03270a940b398b198b794917498a390a3b1938173a0738471a05170515031a940b39887a390a387938493a98397839873a27398715371a341a940974087a3a073507375a1a471a371a341 box27686_28_gram789_run0_eq (run_from_eq row27686Orientation.signs 32 9 0xb562b281b19852b6b175b26591749783b573b27382738173b732b7a8b1a5b265b573b792ba3287419740b7a8b398b26598a392a3b573a273527381732173ba81b7818471874192a03270a940b398b198b794 box27686_28_gram789_run32_eq (box27686_28_gram789_run64_eq))

def box27686_28_gram789 : Tree 12 := .close 73 0xb562b281b19852b6b175b26591749783b573b27382738173b732b7a8b1a5b265b573b792ba3287419740b7a8b398b26598a392a3b573a273527381732173ba81b7818471874192a03270a940b398b198b794917498a390a3b1938173a0738471a05170515031a940b39887a390a387938493a98397839873a27398715371a341a940974087a3a073507375a1a471a371a341
private theorem box27686_28_gram789_checked : box27686_28_gram789.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram788_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram789_run (by decide +kernel)

private def box27686_28_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram788_right.bind (run row27686Orientation.signs 10 0x984084938073847184a787a3a34187a175a1a471))).map Grid.toRows)
private def box27686_28_gram790_run0 : Option (Grid 12) := box27686_28_gram790_run0Rows.map Grid.ofRows
private theorem box27686_28_gram790_run0_eq : (box27686_28_gram788_right.bind (run row27686Orientation.signs 10 0x984084938073847184a787a3a34187a175a1a471)) = box27686_28_gram790_run0 := by decide +kernel

private theorem box27686_28_gram790_run : box27686_28_gram788_right.bind (run row27686Orientation.signs 10 0x984084938073847184a787a3a34187a175a1a471) = box27686_28_gram790_run0 :=
  box27686_28_gram790_run0_eq

private def box27686_28_gram790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram790_run0 0 0 3 7 (3312937759040) false).map Grid.toRows)
private def box27686_28_gram790_left : Option (Grid 12) := box27686_28_gram790_leftRows.map Grid.ofRows
private theorem box27686_28_gram790_left_eq : splitChild? row27686Orientation.signs box27686_28_gram790_run0 0 0 3 7 (3312937759040) false = box27686_28_gram790_left := by decide +kernel

private def box27686_28_gram790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram790_run0 0 0 3 7 (3312937759040) true).map Grid.toRows)
private def box27686_28_gram790_right : Option (Grid 12) := box27686_28_gram790_rightRows.map Grid.ofRows
private theorem box27686_28_gram790_right_eq : splitChild? row27686Orientation.signs box27686_28_gram790_run0 0 0 3 7 (3312937759040) true = box27686_28_gram790_right := by decide +kernel

private def box27686_28_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram790_left.bind (run row27686Orientation.signs 17 0x6320b3989873605297a387a38793a983527350313270a9409740a073a37153717031))).map Grid.toRows)
private def box27686_28_gram791_run0 : Option (Grid 12) := box27686_28_gram791_run0Rows.map Grid.ofRows
private theorem box27686_28_gram791_run0_eq : (box27686_28_gram790_left.bind (run row27686Orientation.signs 17 0x6320b3989873605297a387a38793a983527350313270a9409740a073a37153717031)) = box27686_28_gram791_run0 := by decide +kernel

private theorem box27686_28_gram791_run : box27686_28_gram790_left.bind (run row27686Orientation.signs 17 0x6320b3989873605297a387a38793a983527350313270a9409740a073a37153717031) = box27686_28_gram791_run0 :=
  box27686_28_gram791_run0_eq

private def box27686_28_gram791_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram791_run0 0 0 1 7 (-102052188505407) false).map Grid.toRows)
private def box27686_28_gram791_left : Option (Grid 12) := box27686_28_gram791_leftRows.map Grid.ofRows
private theorem box27686_28_gram791_left_eq : splitChild? row27686Orientation.signs box27686_28_gram791_run0 0 0 1 7 (-102052188505407) false = box27686_28_gram791_left := by decide +kernel

private def box27686_28_gram791_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram791_run0 0 0 1 7 (-102052188505407) true).map Grid.toRows)
private def box27686_28_gram791_right : Option (Grid 12) := box27686_28_gram791_rightRows.map Grid.ofRows
private theorem box27686_28_gram791_right_eq : splitChild? row27686Orientation.signs box27686_28_gram791_run0 0 0 1 7 (-102052188505407) true = box27686_28_gram791_right := by decide +kernel

private def box27686_28_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram791_left.bind (run row27686Orientation.signs 11 0x93a8a9839873a940974087a390a3a073a471a3717031))).map Grid.toRows)
private def box27686_28_gram792_run0 : Option (Grid 12) := box27686_28_gram792_run0Rows.map Grid.ofRows
private theorem box27686_28_gram792_run0_eq : (box27686_28_gram791_left.bind (run row27686Orientation.signs 11 0x93a8a9839873a940974087a390a3a073a471a3717031)) = box27686_28_gram792_run0 := by decide +kernel

private theorem box27686_28_gram792_run : box27686_28_gram791_left.bind (run row27686Orientation.signs 11 0x93a8a9839873a940974087a390a3a073a471a3717031) = box27686_28_gram792_run0 :=
  box27686_28_gram792_run0_eq

def box27686_28_gram792 : Tree 12 := .close 11 0x93a8a9839873a940974087a390a3a073a471a3717031
private theorem box27686_28_gram792_checked : box27686_28_gram792.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram791_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram792_run (by decide +kernel)

private def box27686_28_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram791_right.bind (run row27686Orientation.signs 32 0x85b995b8b59895b696a596a39873b57395738573a653b7926352957185715371874192a096703270a9409740a675b794917497a387a395a390a38493a983a27352738173a073765375a1a3716371537143717031))).map Grid.toRows)
private def box27686_28_gram793_run0 : Option (Grid 12) := box27686_28_gram793_run0Rows.map Grid.ofRows
private theorem box27686_28_gram793_run0_eq : (box27686_28_gram791_right.bind (run row27686Orientation.signs 32 0x85b995b8b59895b696a596a39873b57395738573a653b7926352957185715371874192a096703270a9409740a675b794917497a387a395a390a38493a983a27352738173a073765375a1a3716371537143717031)) = box27686_28_gram793_run0 := by decide +kernel

private def box27686_28_gram793_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram793_run0.bind (run row27686Orientation.signs 10 0x85b995b8b59895b696a596a39873b57395738573))).map Grid.toRows)
private def box27686_28_gram793_run32 : Option (Grid 12) := box27686_28_gram793_run32Rows.map Grid.ofRows
private theorem box27686_28_gram793_run32_eq : (box27686_28_gram793_run0.bind (run row27686Orientation.signs 10 0x85b995b8b59895b696a596a39873b57395738573)) = box27686_28_gram793_run32 := by decide +kernel

private theorem box27686_28_gram793_run : box27686_28_gram791_right.bind (run row27686Orientation.signs 42 0x85b995b8b59895b696a596a39873b57395738573a653b7926352957185715371874192a096703270a9409740a675b794917497a387a395a390a38493a983a27352738173a073765375a1a3716371537143717031) = box27686_28_gram793_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x85b995b8b59895b696a596a39873b57395738573a653b7926352957185715371874192a096703270a9409740a675b794917497a387a395a390a38493a983a27352738173a073765375a1a3716371537143717031 box27686_28_gram793_run0_eq (box27686_28_gram793_run32_eq)

def box27686_28_gram793 : Tree 12 := .close 42 0x85b995b8b59895b696a596a39873b57395738573a653b7926352957185715371874192a096703270a9409740a675b794917497a387a395a390a38493a983a27352738173a073765375a1a3716371537143717031
private theorem box27686_28_gram793_checked : box27686_28_gram793.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram791_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram793_run (by decide +kernel)

def box27686_28_gram791 : Tree 12 := .split 17 0x6320b3989873605297a387a38793a983527350313270a9409740a073a37153717031 1 7 (-102052188505407) box27686_28_gram792 box27686_28_gram793
private theorem box27686_28_gram791_checked : box27686_28_gram791.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram790_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram791_run box27686_28_gram791_left_eq box27686_28_gram791_right_eq box27686_28_gram792_checked box27686_28_gram793_checked

private def box27686_28_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram790_right.bind (run row27686Orientation.signs 32 0xb253b562b352b28152b6b1a5b265ba73b573b273b1738173b732b7a8b2a8b265b5738273ba81b781b398b1988793b1939873917381739740b398b79497a387a390a38793a9839873a2735273a34140313270a940974087a32173a073a371537143717031))).map Grid.toRows)
private def box27686_28_gram794_run0 : Option (Grid 12) := box27686_28_gram794_run0Rows.map Grid.ofRows
private theorem box27686_28_gram794_run0_eq : (box27686_28_gram790_right.bind (run row27686Orientation.signs 32 0xb253b562b352b28152b6b1a5b265ba73b573b273b1738173b732b7a8b2a8b265b5738273ba81b781b398b1988793b1939873917381739740b398b79497a387a390a38793a9839873a2735273a34140313270a940974087a32173a073a371537143717031)) = box27686_28_gram794_run0 := by decide +kernel

private def box27686_28_gram794_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram794_run0.bind (run row27686Orientation.signs 18 0xb253b562b352b28152b6b1a5b265ba73b573b273b1738173b732b7a8b2a8b265b5738273))).map Grid.toRows)
private def box27686_28_gram794_run32 : Option (Grid 12) := box27686_28_gram794_run32Rows.map Grid.ofRows
private theorem box27686_28_gram794_run32_eq : (box27686_28_gram794_run0.bind (run row27686Orientation.signs 18 0xb253b562b352b28152b6b1a5b265ba73b573b273b1738173b732b7a8b2a8b265b5738273)) = box27686_28_gram794_run32 := by decide +kernel

private theorem box27686_28_gram794_run : box27686_28_gram790_right.bind (run row27686Orientation.signs 50 0xb253b562b352b28152b6b1a5b265ba73b573b273b1738173b732b7a8b2a8b265b5738273ba81b781b398b1988793b1939873917381739740b398b79497a387a390a38793a9839873a2735273a34140313270a940974087a32173a073a371537143717031) = box27686_28_gram794_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0xb253b562b352b28152b6b1a5b265ba73b573b273b1738173b732b7a8b2a8b265b5738273ba81b781b398b1988793b1939873917381739740b398b79497a387a390a38793a9839873a2735273a34140313270a940974087a32173a073a371537143717031 box27686_28_gram794_run0_eq (box27686_28_gram794_run32_eq)

def box27686_28_gram794 : Tree 12 := .close 50 0xb253b562b352b28152b6b1a5b265ba73b573b273b1738173b732b7a8b2a8b265b5738273ba81b781b398b1988793b1939873917381739740b398b79497a387a390a38793a9839873a2735273a34140313270a940974087a32173a073a371537143717031
private theorem box27686_28_gram794_checked : box27686_28_gram794.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram790_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram794_run (by decide +kernel)

def box27686_28_gram790 : Tree 12 := .split 10 0x984084938073847184a787a3a34187a175a1a471 3 7 (3312937759040) box27686_28_gram791 box27686_28_gram794
private theorem box27686_28_gram790_checked : box27686_28_gram790.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram788_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram790_run box27686_28_gram790_left_eq box27686_28_gram790_right_eq box27686_28_gram791_checked box27686_28_gram794_checked

def box27686_28_gram788 : Tree 12 := .split 10 0x927398319731403132709143a471a37143717031 1 10 (129970111187522) box27686_28_gram789 box27686_28_gram790
private theorem box27686_28_gram788_checked : box27686_28_gram788.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram782_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram788_run box27686_28_gram788_left_eq box27686_28_gram788_right_eq box27686_28_gram789_checked box27686_28_gram790_checked

def box27686_28_gram782 : Tree 12 := .split 1 0x9173 1 7 (-107688636678230) box27686_28_gram783 box27686_28_gram788
private theorem box27686_28_gram782_checked : box27686_28_gram782.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram781_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram782_run box27686_28_gram782_left_eq box27686_28_gram782_right_eq box27686_28_gram783_checked box27686_28_gram788_checked

private def box27686_28_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram781_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_28_gram795_run0 : Option (Grid 12) := box27686_28_gram795_run0Rows.map Grid.ofRows
private theorem box27686_28_gram795_run0_eq : (box27686_28_gram781_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_28_gram795_run0 := by decide +kernel

private theorem box27686_28_gram795_run : box27686_28_gram781_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_28_gram795_run0 :=
  box27686_28_gram795_run0_eq

private def box27686_28_gram795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram795_run0 0 0 1 7 (-107688636678230) false).map Grid.toRows)
private def box27686_28_gram795_left : Option (Grid 12) := box27686_28_gram795_leftRows.map Grid.ofRows
private theorem box27686_28_gram795_left_eq : splitChild? row27686Orientation.signs box27686_28_gram795_run0 0 0 1 7 (-107688636678230) false = box27686_28_gram795_left := by decide +kernel

private def box27686_28_gram795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram795_run0 0 0 1 7 (-107688636678230) true).map Grid.toRows)
private def box27686_28_gram795_right : Option (Grid 12) := box27686_28_gram795_rightRows.map Grid.ofRows
private theorem box27686_28_gram795_right_eq : splitChild? row27686Orientation.signs box27686_28_gram795_run0 0 0 1 7 (-107688636678230) true = box27686_28_gram795_right := by decide +kernel

private def box27686_28_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram795_left.bind (run row27686Orientation.signs 17 0x984084a787938493907380739871974087a35073a34140319143a471437197417031))).map Grid.toRows)
private def box27686_28_gram796_run0 : Option (Grid 12) := box27686_28_gram796_run0Rows.map Grid.ofRows
private theorem box27686_28_gram796_run0_eq : (box27686_28_gram795_left.bind (run row27686Orientation.signs 17 0x984084a787938493907380739871974087a35073a34140319143a471437197417031)) = box27686_28_gram796_run0 := by decide +kernel

private theorem box27686_28_gram796_run : box27686_28_gram795_left.bind (run row27686Orientation.signs 17 0x984084a787938493907380739871974087a35073a34140319143a471437197417031) = box27686_28_gram796_run0 :=
  box27686_28_gram796_run0_eq

private def box27686_28_gram796_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram796_run0 0 0 1 10 (129970111187522) false).map Grid.toRows)
private def box27686_28_gram796_left : Option (Grid 12) := box27686_28_gram796_leftRows.map Grid.ofRows
private theorem box27686_28_gram796_left_eq : splitChild? row27686Orientation.signs box27686_28_gram796_run0 0 0 1 10 (129970111187522) false = box27686_28_gram796_left := by decide +kernel

private def box27686_28_gram796_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram796_run0 0 0 1 10 (129970111187522) true).map Grid.toRows)
private def box27686_28_gram796_right : Option (Grid 12) := box27686_28_gram796_rightRows.map Grid.ofRows
private theorem box27686_28_gram796_right_eq : splitChild? row27686Orientation.signs box27686_28_gram796_run0 0 0 1 10 (129970111187522) true = box27686_28_gram796_right := by decide +kernel

private def box27686_28_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram796_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a341))).map Grid.toRows)
private def box27686_28_gram797_run0 : Option (Grid 12) := box27686_28_gram797_run0Rows.map Grid.ofRows
private theorem box27686_28_gram797_run0_eq : (box27686_28_gram796_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a341)) = box27686_28_gram797_run0 := by decide +kernel

private theorem box27686_28_gram797_run : box27686_28_gram796_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a341) = box27686_28_gram797_run0 :=
  box27686_28_gram797_run0_eq

def box27686_28_gram797 : Tree 12 := .close 5 0xa094a983a073a471a341
private theorem box27686_28_gram797_checked : box27686_28_gram797.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram796_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram797_run (by decide +kernel)

private def box27686_28_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram796_right.bind (run row27686Orientation.signs 13 0x93a898a3a9839873a341a490a94087a3a983a073a471a051a341))).map Grid.toRows)
private def box27686_28_gram798_run0 : Option (Grid 12) := box27686_28_gram798_run0Rows.map Grid.ofRows
private theorem box27686_28_gram798_run0_eq : (box27686_28_gram796_right.bind (run row27686Orientation.signs 13 0x93a898a3a9839873a341a490a94087a3a983a073a471a051a341)) = box27686_28_gram798_run0 := by decide +kernel

private theorem box27686_28_gram798_run : box27686_28_gram796_right.bind (run row27686Orientation.signs 13 0x93a898a3a9839873a341a490a94087a3a983a073a471a051a341) = box27686_28_gram798_run0 :=
  box27686_28_gram798_run0_eq

def box27686_28_gram798 : Tree 12 := .close 13 0x93a898a3a9839873a341a490a94087a3a983a073a471a051a341
private theorem box27686_28_gram798_checked : box27686_28_gram798.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram796_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram798_run (by decide +kernel)

def box27686_28_gram796 : Tree 12 := .split 17 0x984084a787938493907380739871974087a35073a34140319143a471437197417031 1 10 (129970111187522) box27686_28_gram797 box27686_28_gram798
private theorem box27686_28_gram796_checked : box27686_28_gram796.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram795_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram796_run box27686_28_gram796_left_eq box27686_28_gram796_right_eq box27686_28_gram797_checked box27686_28_gram798_checked

private def box27686_28_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram795_right.bind (run row27686Orientation.signs 21 0x87938493984090738073847184a78793849398719740914087a3a34140319143a471a371437197417031))).map Grid.toRows)
private def box27686_28_gram799_run0 : Option (Grid 12) := box27686_28_gram799_run0Rows.map Grid.ofRows
private theorem box27686_28_gram799_run0_eq : (box27686_28_gram795_right.bind (run row27686Orientation.signs 21 0x87938493984090738073847184a78793849398719740914087a3a34140319143a471a371437197417031)) = box27686_28_gram799_run0 := by decide +kernel

private theorem box27686_28_gram799_run : box27686_28_gram795_right.bind (run row27686Orientation.signs 21 0x87938493984090738073847184a78793849398719740914087a3a34140319143a471a371437197417031) = box27686_28_gram799_run0 :=
  box27686_28_gram799_run0_eq

private def box27686_28_gram799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram799_run0 0 0 1 10 (129970111187522) false).map Grid.toRows)
private def box27686_28_gram799_left : Option (Grid 12) := box27686_28_gram799_leftRows.map Grid.ofRows
private theorem box27686_28_gram799_left_eq : splitChild? row27686Orientation.signs box27686_28_gram799_run0 0 0 1 10 (129970111187522) false = box27686_28_gram799_left := by decide +kernel

private def box27686_28_gram799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram799_run0 0 0 1 10 (129970111187522) true).map Grid.toRows)
private def box27686_28_gram799_right : Option (Grid 12) := box27686_28_gram799_rightRows.map Grid.ofRows
private theorem box27686_28_gram799_right_eq : splitChild? row27686Orientation.signs box27686_28_gram799_run0 0 0 1 10 (129970111187522) true = box27686_28_gram799_right := by decide +kernel

private def box27686_28_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram799_left.bind (run row27686Orientation.signs 23 0xa983a341a490a370a94040a890a4a094a08490a3a983a0738073a341a490a94084a787a3a983a073a471a371a341))).map Grid.toRows)
private def box27686_28_gram800_run0 : Option (Grid 12) := box27686_28_gram800_run0Rows.map Grid.ofRows
private theorem box27686_28_gram800_run0_eq : (box27686_28_gram799_left.bind (run row27686Orientation.signs 23 0xa983a341a490a370a94040a890a4a094a08490a3a983a0738073a341a490a94084a787a3a983a073a471a371a341)) = box27686_28_gram800_run0 := by decide +kernel

private theorem box27686_28_gram800_run : box27686_28_gram799_left.bind (run row27686Orientation.signs 23 0xa983a341a490a370a94040a890a4a094a08490a3a983a0738073a341a490a94084a787a3a983a073a471a371a341) = box27686_28_gram800_run0 :=
  box27686_28_gram800_run0_eq

def box27686_28_gram800 : Tree 12 := .close 23 0xa983a341a490a370a94040a890a4a094a08490a3a983a0738073a341a490a94084a787a3a983a073a471a371a341
private theorem box27686_28_gram800_checked : box27686_28_gram800.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram799_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram800_run (by decide +kernel)

private def box27686_28_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram799_right.bind (run row27686Orientation.signs 4 0x87a3a34175a1a471))).map Grid.toRows)
private def box27686_28_gram801_run0 : Option (Grid 12) := box27686_28_gram801_run0Rows.map Grid.ofRows
private theorem box27686_28_gram801_run0_eq : (box27686_28_gram799_right.bind (run row27686Orientation.signs 4 0x87a3a34175a1a471)) = box27686_28_gram801_run0 := by decide +kernel

private theorem box27686_28_gram801_run : box27686_28_gram799_right.bind (run row27686Orientation.signs 4 0x87a3a34175a1a471) = box27686_28_gram801_run0 :=
  box27686_28_gram801_run0_eq

private def box27686_28_gram801_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram801_run0 0 0 3 7 (15074752960754) false).map Grid.toRows)
private def box27686_28_gram801_left : Option (Grid 12) := box27686_28_gram801_leftRows.map Grid.ofRows
private theorem box27686_28_gram801_left_eq : splitChild? row27686Orientation.signs box27686_28_gram801_run0 0 0 3 7 (15074752960754) false = box27686_28_gram801_left := by decide +kernel

private def box27686_28_gram801_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram801_run0 0 0 3 7 (15074752960754) true).map Grid.toRows)
private def box27686_28_gram801_right : Option (Grid 12) := box27686_28_gram801_rightRows.map Grid.ofRows
private theorem box27686_28_gram801_right_eq : splitChild? row27686Orientation.signs box27686_28_gram801_run0 0 0 3 7 (15074752960754) true = box27686_28_gram801_right := by decide +kernel

private def box27686_28_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram801_left.bind (run row27686Orientation.signs 27 0x52b6b573b273b732b7a8b398b265b573ba81b781b198b7948793b1939783987352739173817332709740b39887a39873a37153717031))).map Grid.toRows)
private def box27686_28_gram802_run0 : Option (Grid 12) := box27686_28_gram802_run0Rows.map Grid.ofRows
private theorem box27686_28_gram802_run0_eq : (box27686_28_gram801_left.bind (run row27686Orientation.signs 27 0x52b6b573b273b732b7a8b398b265b573ba81b781b198b7948793b1939783987352739173817332709740b39887a39873a37153717031)) = box27686_28_gram802_run0 := by decide +kernel

private theorem box27686_28_gram802_run : box27686_28_gram801_left.bind (run row27686Orientation.signs 27 0x52b6b573b273b732b7a8b398b265b573ba81b781b198b7948793b1939783987352739173817332709740b39887a39873a37153717031) = box27686_28_gram802_run0 :=
  box27686_28_gram802_run0_eq

def box27686_28_gram802 : Tree 12 := .close 27 0x52b6b573b273b732b7a8b398b265b573ba81b781b198b7948793b1939783987352739173817332709740b39887a39873a37153717031
private theorem box27686_28_gram802_checked : box27686_28_gram802.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram801_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram802_run (by decide +kernel)

private def box27686_28_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram801_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b7a8b2a8b39852b6b265b2a39873b573a2738273ba81b7819740b398b198b794917498a397a387a390a38793b193a983987352738173a34140313270a9409740b39887a387939873a073a371537143717031))).map Grid.toRows)
private def box27686_28_gram803_run0 : Option (Grid 12) := box27686_28_gram803_run0Rows.map Grid.ofRows
private theorem box27686_28_gram803_run0_eq : (box27686_28_gram801_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b7a8b2a8b39852b6b265b2a39873b573a2738273ba81b7819740b398b198b794917498a397a387a390a38793b193a983987352738173a34140313270a9409740b39887a387939873a073a371537143717031)) = box27686_28_gram803_run0 := by decide +kernel

private def box27686_28_gram803_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram803_run0.bind (run row27686Orientation.signs 15 0xb265b573b273b753b562b732b7a8b2a8b39852b6b265b2a39873b573a273))).map Grid.toRows)
private def box27686_28_gram803_run32 : Option (Grid 12) := box27686_28_gram803_run32Rows.map Grid.ofRows
private theorem box27686_28_gram803_run32_eq : (box27686_28_gram803_run0.bind (run row27686Orientation.signs 15 0xb265b573b273b753b562b732b7a8b2a8b39852b6b265b2a39873b573a273)) = box27686_28_gram803_run32 := by decide +kernel

private theorem box27686_28_gram803_run : box27686_28_gram801_right.bind (run row27686Orientation.signs 47 0xb265b573b273b753b562b732b7a8b2a8b39852b6b265b2a39873b573a2738273ba81b7819740b398b198b794917498a397a387a390a38793b193a983987352738173a34140313270a9409740b39887a387939873a073a371537143717031) = box27686_28_gram803_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xb265b573b273b753b562b732b7a8b2a8b39852b6b265b2a39873b573a2738273ba81b7819740b398b198b794917498a397a387a390a38793b193a983987352738173a34140313270a9409740b39887a387939873a073a371537143717031 box27686_28_gram803_run0_eq (box27686_28_gram803_run32_eq)

def box27686_28_gram803 : Tree 12 := .close 47 0xb265b573b273b753b562b732b7a8b2a8b39852b6b265b2a39873b573a2738273ba81b7819740b398b198b794917498a397a387a390a38793b193a983987352738173a34140313270a9409740b39887a387939873a073a371537143717031
private theorem box27686_28_gram803_checked : box27686_28_gram803.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram801_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram803_run (by decide +kernel)

def box27686_28_gram801 : Tree 12 := .split 4 0x87a3a34175a1a471 3 7 (15074752960754) box27686_28_gram802 box27686_28_gram803
private theorem box27686_28_gram801_checked : box27686_28_gram801.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram799_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram801_run box27686_28_gram801_left_eq box27686_28_gram801_right_eq box27686_28_gram802_checked box27686_28_gram803_checked

def box27686_28_gram799 : Tree 12 := .split 21 0x87938493984090738073847184a78793849398719740914087a3a34140319143a471a371437197417031 1 10 (129970111187522) box27686_28_gram800 box27686_28_gram801
private theorem box27686_28_gram799_checked : box27686_28_gram799.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram795_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram799_run box27686_28_gram799_left_eq box27686_28_gram799_right_eq box27686_28_gram800_checked box27686_28_gram801_checked

def box27686_28_gram795 : Tree 12 := .split 1 0x9173 1 7 (-107688636678230) box27686_28_gram796 box27686_28_gram799
private theorem box27686_28_gram795_checked : box27686_28_gram795.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram781_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram795_run box27686_28_gram795_left_eq box27686_28_gram795_right_eq box27686_28_gram796_checked box27686_28_gram799_checked

def box27686_28_gram781 : Tree 12 := .split 1 0xa941 3 7 (9193845359897) box27686_28_gram782 box27686_28_gram795
theorem box27686_28_gram781_checked : box27686_28_gram781.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram780_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram781_run box27686_28_gram781_left_eq box27686_28_gram781_right_eq box27686_28_gram782_checked box27686_28_gram795_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
