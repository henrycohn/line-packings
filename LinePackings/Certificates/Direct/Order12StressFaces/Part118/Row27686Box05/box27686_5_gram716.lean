module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

/-! # Gram checks for row 27686 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_5_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram715_left.bind (run row27686Orientation.signs 4 0x3210923021303210))).map Grid.toRows)
private def box27686_5_gram716_run0 : Option (Grid 12) := box27686_5_gram716_run0Rows.map Grid.ofRows
private theorem box27686_5_gram716_run0_eq : (box27686_5_gram715_left.bind (run row27686Orientation.signs 4 0x3210923021303210)) = box27686_5_gram716_run0 := by decide +kernel

private theorem box27686_5_gram716_run : box27686_5_gram715_left.bind (run row27686Orientation.signs 4 0x3210923021303210) = box27686_5_gram716_run0 :=
  box27686_5_gram716_run0_eq

private def box27686_5_gram716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram716_run0 0 0 1 10 (134169114948800) false).map Grid.toRows)
private def box27686_5_gram716_left : Option (Grid 12) := box27686_5_gram716_leftRows.map Grid.ofRows
private theorem box27686_5_gram716_left_eq : splitChild? row27686Orientation.signs box27686_5_gram716_run0 0 0 1 10 (134169114948800) false = box27686_5_gram716_left := by decide +kernel

private def box27686_5_gram716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram716_run0 0 0 1 10 (134169114948800) true).map Grid.toRows)
private def box27686_5_gram716_right : Option (Grid 12) := box27686_5_gram716_rightRows.map Grid.ofRows
private theorem box27686_5_gram716_right_eq : splitChild? row27686Orientation.signs box27686_5_gram716_run0 0 0 1 10 (134169114948800) true = box27686_5_gram716_right := by decide +kernel

private def box27686_5_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram716_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_5_gram717_run0 : Option (Grid 12) := box27686_5_gram717_run0Rows.map Grid.ofRows
private theorem box27686_5_gram717_run0_eq : (box27686_5_gram716_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_5_gram717_run0 := by decide +kernel

private theorem box27686_5_gram717_run : box27686_5_gram716_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_5_gram717_run0 :=
  box27686_5_gram717_run0_eq

private def box27686_5_gram717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram717_run0 0 0 3 7 (47725812163475) false).map Grid.toRows)
private def box27686_5_gram717_left : Option (Grid 12) := box27686_5_gram717_leftRows.map Grid.ofRows
private theorem box27686_5_gram717_left_eq : splitChild? row27686Orientation.signs box27686_5_gram717_run0 0 0 3 7 (47725812163475) false = box27686_5_gram717_left := by decide +kernel

private def box27686_5_gram717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram717_run0 0 0 3 7 (47725812163475) true).map Grid.toRows)
private def box27686_5_gram717_right : Option (Grid 12) := box27686_5_gram717_rightRows.map Grid.ofRows
private theorem box27686_5_gram717_right_eq : splitChild? row27686Orientation.signs box27686_5_gram717_run0 0 0 3 7 (47725812163475) true = box27686_5_gram717_right := by decide +kernel

private def box27686_5_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram717_left.bind (run row27686Orientation.signs 32 0x61a5a2732173a6212130321061a5a27321733210a6212130321061a5a2732173a65376536352914021303210527321736372403121303210217376536372a37153714371))).map Grid.toRows)
private def box27686_5_gram718_run0 : Option (Grid 12) := box27686_5_gram718_run0Rows.map Grid.ofRows
private theorem box27686_5_gram718_run0_eq : (box27686_5_gram717_left.bind (run row27686Orientation.signs 32 0x61a5a2732173a6212130321061a5a27321733210a6212130321061a5a2732173a65376536352914021303210527321736372403121303210217376536372a37153714371)) = box27686_5_gram718_run0 := by decide +kernel

private def box27686_5_gram718_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram718_run0.bind (run row27686Orientation.signs 2 0x61a5a273))).map Grid.toRows)
private def box27686_5_gram718_run32 : Option (Grid 12) := box27686_5_gram718_run32Rows.map Grid.ofRows
private theorem box27686_5_gram718_run32_eq : (box27686_5_gram718_run0.bind (run row27686Orientation.signs 2 0x61a5a273)) = box27686_5_gram718_run32 := by decide +kernel

private theorem box27686_5_gram718_run : box27686_5_gram717_left.bind (run row27686Orientation.signs 34 0x61a5a2732173a6212130321061a5a27321733210a6212130321061a5a2732173a65376536352914021303210527321736372403121303210217376536372a37153714371) = box27686_5_gram718_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x61a5a2732173a6212130321061a5a27321733210a6212130321061a5a2732173a65376536352914021303210527321736372403121303210217376536372a37153714371 box27686_5_gram718_run0_eq (box27686_5_gram718_run32_eq)

private def box27686_5_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram718_run32 0 0 1 7 (-51654193053204) false).map Grid.toRows)
private def box27686_5_gram718_left : Option (Grid 12) := box27686_5_gram718_leftRows.map Grid.ofRows
private theorem box27686_5_gram718_left_eq : splitChild? row27686Orientation.signs box27686_5_gram718_run32 0 0 1 7 (-51654193053204) false = box27686_5_gram718_left := by decide +kernel

private def box27686_5_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram718_run32 0 0 1 7 (-51654193053204) true).map Grid.toRows)
private def box27686_5_gram718_right : Option (Grid 12) := box27686_5_gram718_rightRows.map Grid.ofRows
private theorem box27686_5_gram718_right_eq : splitChild? row27686Orientation.signs box27686_5_gram718_run32 0 0 1 7 (-51654193053204) true = box27686_5_gram718_right := by decide +kernel

private def box27686_5_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram718_left.bind (run row27686Orientation.signs 26 0x862186b996b898b661a582738173217398719671867197419731a6217621321061a587a3a27321739143a3714371a62121303210))).map Grid.toRows)
private def box27686_5_gram719_run0 : Option (Grid 12) := box27686_5_gram719_run0Rows.map Grid.ofRows
private theorem box27686_5_gram719_run0_eq : (box27686_5_gram718_left.bind (run row27686Orientation.signs 26 0x862186b996b898b661a582738173217398719671867197419731a6217621321061a587a3a27321739143a3714371a62121303210)) = box27686_5_gram719_run0 := by decide +kernel

private theorem box27686_5_gram719_run : box27686_5_gram718_left.bind (run row27686Orientation.signs 26 0x862186b996b898b661a582738173217398719671867197419731a6217621321061a587a3a27321739143a3714371a62121303210) = box27686_5_gram719_run0 :=
  box27686_5_gram719_run0_eq

def box27686_5_gram719 : Tree 12 := .close 26 0x862186b996b898b661a582738173217398719671867197419731a6217621321061a587a3a27321739143a3714371a62121303210
private theorem box27686_5_gram719_checked : box27686_5_gram719.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram718_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram719_run (by decide +kernel)

private def box27686_5_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram718_right.bind (run row27686Orientation.signs 16 0x63b996b8b39898b698719671867163719731617587a3914375a1a37143717621))).map Grid.toRows)
private def box27686_5_gram720_run0 : Option (Grid 12) := box27686_5_gram720_run0Rows.map Grid.ofRows
private theorem box27686_5_gram720_run0_eq : (box27686_5_gram718_right.bind (run row27686Orientation.signs 16 0x63b996b8b39898b698719671867163719731617587a3914375a1a37143717621)) = box27686_5_gram720_run0 := by decide +kernel

private theorem box27686_5_gram720_run : box27686_5_gram718_right.bind (run row27686Orientation.signs 16 0x63b996b8b39898b698719671867163719731617587a3914375a1a37143717621) = box27686_5_gram720_run0 :=
  box27686_5_gram720_run0_eq

def box27686_5_gram720 : Tree 12 := .close 16 0x63b996b8b39898b698719671867163719731617587a3914375a1a37143717621
private theorem box27686_5_gram720_checked : box27686_5_gram720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram718_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram720_run (by decide +kernel)

def box27686_5_gram718 : Tree 12 := .split 34 0x61a5a2732173a6212130321061a5a27321733210a6212130321061a5a2732173a65376536352914021303210527321736372403121303210217376536372a37153714371 1 7 (-51654193053204) box27686_5_gram719 box27686_5_gram720
private theorem box27686_5_gram718_checked : box27686_5_gram718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram717_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram718_run box27686_5_gram718_left_eq box27686_5_gram718_right_eq box27686_5_gram719_checked box27686_5_gram720_checked

private def box27686_5_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram717_right.bind (run row27686Orientation.signs 1 0x2173))).map Grid.toRows)
private def box27686_5_gram721_run0 : Option (Grid 12) := box27686_5_gram721_run0Rows.map Grid.ofRows
private theorem box27686_5_gram721_run0_eq : (box27686_5_gram717_right.bind (run row27686Orientation.signs 1 0x2173)) = box27686_5_gram721_run0 := by decide +kernel

private theorem box27686_5_gram721_run : box27686_5_gram717_right.bind (run row27686Orientation.signs 1 0x2173) = box27686_5_gram721_run0 :=
  box27686_5_gram721_run0_eq

private def box27686_5_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram721_run0 0 0 1 7 (-51654193053204) false).map Grid.toRows)
private def box27686_5_gram721_left : Option (Grid 12) := box27686_5_gram721_leftRows.map Grid.ofRows
private theorem box27686_5_gram721_left_eq : splitChild? row27686Orientation.signs box27686_5_gram721_run0 0 0 1 7 (-51654193053204) false = box27686_5_gram721_left := by decide +kernel

private def box27686_5_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram721_run0 0 0 1 7 (-51654193053204) true).map Grid.toRows)
private def box27686_5_gram721_right : Option (Grid 12) := box27686_5_gram721_rightRows.map Grid.ofRows
private theorem box27686_5_gram721_right_eq : splitChild? row27686Orientation.signs box27686_5_gram721_run0 0 0 1 7 (-51654193053204) true = box27686_5_gram721_right := by decide +kernel

private def box27686_5_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram721_left.bind (run row27686Orientation.signs 32 0x76b3b763b753765363527632b781874163b996b8b398b19852b6b1849174b2a381939783b57376929672637287a1b7819731862192a0984096b8b3989174b193819397838273807387a184718741903186219840b39884a7b7949174819397838273807387a187419840914081938073847187419031984091408493a9838173807361528471874198a084a0a9408493a983a273527321738073987197314031327087a3a0739143a07275a1a471a371537143717031))).map Grid.toRows)
private def box27686_5_gram722_run0 : Option (Grid 12) := box27686_5_gram722_run0Rows.map Grid.ofRows
private theorem box27686_5_gram722_run0_eq : (box27686_5_gram721_left.bind (run row27686Orientation.signs 32 0x76b3b763b753765363527632b781874163b996b8b398b19852b6b1849174b2a381939783b57376929672637287a1b7819731862192a0984096b8b3989174b193819397838273807387a184718741903186219840b39884a7b7949174819397838273807387a187419840914081938073847187419031984091408493a9838173807361528471874198a084a0a9408493a983a273527321738073987197314031327087a3a0739143a07275a1a471a371537143717031)) = box27686_5_gram722_run0 := by decide +kernel

private def box27686_5_gram722_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram722_run0.bind (run row27686Orientation.signs 32 0x76b3b763b753765363527632b781874163b996b8b398b19852b6b1849174b2a381939783b57376929672637287a1b7819731862192a0984096b8b3989174b193819397838273807387a184718741903186219840b39884a7b7949174819397838273807387a187419840914081938073847187419031))).map Grid.toRows)
private def box27686_5_gram722_run32 : Option (Grid 12) := box27686_5_gram722_run32Rows.map Grid.ofRows
private theorem box27686_5_gram722_run32_eq : (box27686_5_gram722_run0.bind (run row27686Orientation.signs 32 0x76b3b763b753765363527632b781874163b996b8b398b19852b6b1849174b2a381939783b57376929672637287a1b7819731862192a0984096b8b3989174b193819397838273807387a184718741903186219840b39884a7b7949174819397838273807387a187419840914081938073847187419031)) = box27686_5_gram722_run32 := by decide +kernel

private def box27686_5_gram722_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram722_run32.bind (run row27686Orientation.signs 27 0x76b3b763b753765363527632b781874163b996b8b398b19852b6b1849174b2a381939783b57376929672637287a1b7819731862192a0))).map Grid.toRows)
private def box27686_5_gram722_run64 : Option (Grid 12) := box27686_5_gram722_run64Rows.map Grid.ofRows
private theorem box27686_5_gram722_run64_eq : (box27686_5_gram722_run32.bind (run row27686Orientation.signs 27 0x76b3b763b753765363527632b781874163b996b8b398b19852b6b1849174b2a381939783b57376929672637287a1b7819731862192a0)) = box27686_5_gram722_run64 := by decide +kernel

private theorem box27686_5_gram722_run : box27686_5_gram721_left.bind (run row27686Orientation.signs 91 0x76b3b763b753765363527632b781874163b996b8b398b19852b6b1849174b2a381939783b57376929672637287a1b7819731862192a0984096b8b3989174b193819397838273807387a184718741903186219840b39884a7b7949174819397838273807387a187419840914081938073847187419031984091408493a9838173807361528471874198a084a0a9408493a983a273527321738073987197314031327087a3a0739143a07275a1a471a371537143717031) = box27686_5_gram722_run64 :=
  run_from_eq row27686Orientation.signs 32 59 0x76b3b763b753765363527632b781874163b996b8b398b19852b6b1849174b2a381939783b57376929672637287a1b7819731862192a0984096b8b3989174b193819397838273807387a184718741903186219840b39884a7b7949174819397838273807387a187419840914081938073847187419031984091408493a9838173807361528471874198a084a0a9408493a983a273527321738073987197314031327087a3a0739143a07275a1a471a371537143717031 box27686_5_gram722_run0_eq (run_from_eq row27686Orientation.signs 32 27 0x76b3b763b753765363527632b781874163b996b8b398b19852b6b1849174b2a381939783b57376929672637287a1b7819731862192a0984096b8b3989174b193819397838273807387a184718741903186219840b39884a7b7949174819397838273807387a187419840914081938073847187419031 box27686_5_gram722_run32_eq (box27686_5_gram722_run64_eq))

def box27686_5_gram722 : Tree 12 := .close 91 0x76b3b763b753765363527632b781874163b996b8b398b19852b6b1849174b2a381939783b57376929672637287a1b7819731862192a0984096b8b3989174b193819397838273807387a184718741903186219840b39884a7b7949174819397838273807387a187419840914081938073847187419031984091408493a9838173807361528471874198a084a0a9408493a983a273527321738073987197314031327087a3a0739143a07275a1a471a371537143717031
private theorem box27686_5_gram722_checked : box27686_5_gram722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram721_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram722_run (by decide +kernel)

private def box27686_5_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram721_right.bind (run row27686Orientation.signs 32 0x86b996b898b69671867176219840914061a5a62184a02130321061a584939783a273817321738073a6537653635298715371973140316320321087a352732173a0739143a072607287a175a1a471a37153714371703121303210))).map Grid.toRows)
private def box27686_5_gram723_run0 : Option (Grid 12) := box27686_5_gram723_run0Rows.map Grid.ofRows
private theorem box27686_5_gram723_run0_eq : (box27686_5_gram721_right.bind (run row27686Orientation.signs 32 0x86b996b898b69671867176219840914061a5a62184a02130321061a584939783a273817321738073a6537653635298715371973140316320321087a352732173a0739143a072607287a175a1a471a37153714371703121303210)) = box27686_5_gram723_run0 := by decide +kernel

private def box27686_5_gram723_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram723_run0.bind (run row27686Orientation.signs 13 0x86b996b898b69671867176219840914061a5a62184a021303210))).map Grid.toRows)
private def box27686_5_gram723_run32 : Option (Grid 12) := box27686_5_gram723_run32Rows.map Grid.ofRows
private theorem box27686_5_gram723_run32_eq : (box27686_5_gram723_run0.bind (run row27686Orientation.signs 13 0x86b996b898b69671867176219840914061a5a62184a021303210)) = box27686_5_gram723_run32 := by decide +kernel

private theorem box27686_5_gram723_run : box27686_5_gram721_right.bind (run row27686Orientation.signs 45 0x86b996b898b69671867176219840914061a5a62184a02130321061a584939783a273817321738073a6537653635298715371973140316320321087a352732173a0739143a072607287a175a1a471a37153714371703121303210) = box27686_5_gram723_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x86b996b898b69671867176219840914061a5a62184a02130321061a584939783a273817321738073a6537653635298715371973140316320321087a352732173a0739143a072607287a175a1a471a37153714371703121303210 box27686_5_gram723_run0_eq (box27686_5_gram723_run32_eq)

def box27686_5_gram723 : Tree 12 := .close 45 0x86b996b898b69671867176219840914061a5a62184a02130321061a584939783a273817321738073a6537653635298715371973140316320321087a352732173a0739143a072607287a175a1a471a37153714371703121303210
private theorem box27686_5_gram723_checked : box27686_5_gram723.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram721_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram723_run (by decide +kernel)

def box27686_5_gram721 : Tree 12 := .split 1 0x2173 1 7 (-51654193053204) box27686_5_gram722 box27686_5_gram723
private theorem box27686_5_gram721_checked : box27686_5_gram721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram717_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram721_run box27686_5_gram721_left_eq box27686_5_gram721_right_eq box27686_5_gram722_checked box27686_5_gram723_checked

def box27686_5_gram717 : Tree 12 := .split 4 0x437575a154a1a471 3 7 (47725812163475) box27686_5_gram718 box27686_5_gram721
private theorem box27686_5_gram717_checked : box27686_5_gram717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram716_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram717_run box27686_5_gram717_left_eq box27686_5_gram717_right_eq box27686_5_gram718_checked box27686_5_gram721_checked

private def box27686_5_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram716_right.bind (run row27686Orientation.signs 3 0x437575a154a1))).map Grid.toRows)
private def box27686_5_gram724_run0 : Option (Grid 12) := box27686_5_gram724_run0Rows.map Grid.ofRows
private theorem box27686_5_gram724_run0_eq : (box27686_5_gram716_right.bind (run row27686Orientation.signs 3 0x437575a154a1)) = box27686_5_gram724_run0 := by decide +kernel

private theorem box27686_5_gram724_run : box27686_5_gram716_right.bind (run row27686Orientation.signs 3 0x437575a154a1) = box27686_5_gram724_run0 :=
  box27686_5_gram724_run0_eq

private def box27686_5_gram724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram724_run0 0 0 3 7 (47725812163475) false).map Grid.toRows)
private def box27686_5_gram724_left : Option (Grid 12) := box27686_5_gram724_leftRows.map Grid.ofRows
private theorem box27686_5_gram724_left_eq : splitChild? row27686Orientation.signs box27686_5_gram724_run0 0 0 3 7 (47725812163475) false = box27686_5_gram724_left := by decide +kernel

private def box27686_5_gram724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram724_run0 0 0 3 7 (47725812163475) true).map Grid.toRows)
private def box27686_5_gram724_right : Option (Grid 12) := box27686_5_gram724_rightRows.map Grid.ofRows
private theorem box27686_5_gram724_right_eq : splitChild? row27686Orientation.signs box27686_5_gram724_run0 0 0 3 7 (47725812163475) true = box27686_5_gram724_right := by decide +kernel

private def box27686_5_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram724_left.bind (run row27686Orientation.signs 20 0x61a5a2732173213032102173a6537653635221303210527321736372213032102173a37153714371))).map Grid.toRows)
private def box27686_5_gram725_run0 : Option (Grid 12) := box27686_5_gram725_run0Rows.map Grid.ofRows
private theorem box27686_5_gram725_run0_eq : (box27686_5_gram724_left.bind (run row27686Orientation.signs 20 0x61a5a2732173213032102173a6537653635221303210527321736372213032102173a37153714371)) = box27686_5_gram725_run0 := by decide +kernel

private theorem box27686_5_gram725_run : box27686_5_gram724_left.bind (run row27686Orientation.signs 20 0x61a5a2732173213032102173a6537653635221303210527321736372213032102173a37153714371) = box27686_5_gram725_run0 :=
  box27686_5_gram725_run0_eq

private def box27686_5_gram725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram725_run0 0 0 1 10 (145956960933885) false).map Grid.toRows)
private def box27686_5_gram725_left : Option (Grid 12) := box27686_5_gram725_leftRows.map Grid.ofRows
private theorem box27686_5_gram725_left_eq : splitChild? row27686Orientation.signs box27686_5_gram725_run0 0 0 1 10 (145956960933885) false = box27686_5_gram725_left := by decide +kernel

private def box27686_5_gram725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram725_run0 0 0 1 10 (145956960933885) true).map Grid.toRows)
private def box27686_5_gram725_right : Option (Grid 12) := box27686_5_gram725_rightRows.map Grid.ofRows
private theorem box27686_5_gram725_right_eq : splitChild? row27686Orientation.signs box27686_5_gram725_run0 0 0 1 10 (145956960933885) true = box27686_5_gram725_right := by decide +kernel

private def box27686_5_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram725_left.bind (run row27686Orientation.signs 9 0x914061a54031a62143a761a587a1a471a621))).map Grid.toRows)
private def box27686_5_gram726_run0 : Option (Grid 12) := box27686_5_gram726_run0Rows.map Grid.ofRows
private theorem box27686_5_gram726_run0_eq : (box27686_5_gram725_left.bind (run row27686Orientation.signs 9 0x914061a54031a62143a761a587a1a471a621)) = box27686_5_gram726_run0 := by decide +kernel

private theorem box27686_5_gram726_run : box27686_5_gram725_left.bind (run row27686Orientation.signs 9 0x914061a54031a62143a761a587a1a471a621) = box27686_5_gram726_run0 :=
  box27686_5_gram726_run0_eq

private def box27686_5_gram726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram726_run0 0 0 1 7 (-51654193053204) false).map Grid.toRows)
private def box27686_5_gram726_left : Option (Grid 12) := box27686_5_gram726_leftRows.map Grid.ofRows
private theorem box27686_5_gram726_left_eq : splitChild? row27686Orientation.signs box27686_5_gram726_run0 0 0 1 7 (-51654193053204) false = box27686_5_gram726_left := by decide +kernel

private def box27686_5_gram726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram726_run0 0 0 1 7 (-51654193053204) true).map Grid.toRows)
private def box27686_5_gram726_right : Option (Grid 12) := box27686_5_gram726_rightRows.map Grid.ofRows
private theorem box27686_5_gram726_right_eq : splitChild? row27686Orientation.signs box27686_5_gram726_run0 0 0 1 7 (-51654193053204) true = box27686_5_gram726_right := by decide +kernel

private def box27686_5_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram726_left.bind (run row27686Orientation.signs 18 0x96b898b69671867197417621984084a787a380a32173a07380739143a471a37143717031))).map Grid.toRows)
private def box27686_5_gram727_run0 : Option (Grid 12) := box27686_5_gram727_run0Rows.map Grid.ofRows
private theorem box27686_5_gram727_run0_eq : (box27686_5_gram726_left.bind (run row27686Orientation.signs 18 0x96b898b69671867197417621984084a787a380a32173a07380739143a471a37143717031)) = box27686_5_gram727_run0 := by decide +kernel

private theorem box27686_5_gram727_run : box27686_5_gram726_left.bind (run row27686Orientation.signs 18 0x96b898b69671867197417621984084a787a380a32173a07380739143a471a37143717031) = box27686_5_gram727_run0 :=
  box27686_5_gram727_run0_eq

def box27686_5_gram727 : Tree 12 := .close 18 0x96b898b69671867197417621984084a787a380a32173a07380739143a471a37143717031
private theorem box27686_5_gram727_checked : box27686_5_gram727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram726_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram727_run (by decide +kernel)

private def box27686_5_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram726_right.bind (run row27686Orientation.signs 23 0x96b898b6967186719731762198402130321084a7617587a380a32173a073914387a175a1a471a371437170317621))).map Grid.toRows)
private def box27686_5_gram728_run0 : Option (Grid 12) := box27686_5_gram728_run0Rows.map Grid.ofRows
private theorem box27686_5_gram728_run0_eq : (box27686_5_gram726_right.bind (run row27686Orientation.signs 23 0x96b898b6967186719731762198402130321084a7617587a380a32173a073914387a175a1a471a371437170317621)) = box27686_5_gram728_run0 := by decide +kernel

private theorem box27686_5_gram728_run : box27686_5_gram726_right.bind (run row27686Orientation.signs 23 0x96b898b6967186719731762198402130321084a7617587a380a32173a073914387a175a1a471a371437170317621) = box27686_5_gram728_run0 :=
  box27686_5_gram728_run0_eq

def box27686_5_gram728 : Tree 12 := .close 23 0x96b898b6967186719731762198402130321084a7617587a380a32173a073914387a175a1a471a371437170317621
private theorem box27686_5_gram728_checked : box27686_5_gram728.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram726_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram728_run (by decide +kernel)

def box27686_5_gram726 : Tree 12 := .split 9 0x914061a54031a62143a761a587a1a471a621 1 7 (-51654193053204) box27686_5_gram727 box27686_5_gram728
private theorem box27686_5_gram726_checked : box27686_5_gram726.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram725_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram726_run box27686_5_gram726_left_eq box27686_5_gram726_right_eq box27686_5_gram727_checked box27686_5_gram728_checked

private def box27686_5_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram725_right.bind (run row27686Orientation.signs 19 0x8261a6518621914061a58273a6514031a62143a761a587a3a27387a1a471a371a62121303210))).map Grid.toRows)
private def box27686_5_gram729_run0 : Option (Grid 12) := box27686_5_gram729_run0Rows.map Grid.ofRows
private theorem box27686_5_gram729_run0_eq : (box27686_5_gram725_right.bind (run row27686Orientation.signs 19 0x8261a6518621914061a58273a6514031a62143a761a587a3a27387a1a471a371a62121303210)) = box27686_5_gram729_run0 := by decide +kernel

private theorem box27686_5_gram729_run : box27686_5_gram725_right.bind (run row27686Orientation.signs 19 0x8261a6518621914061a58273a6514031a62143a761a587a3a27387a1a471a371a62121303210) = box27686_5_gram729_run0 :=
  box27686_5_gram729_run0_eq

private def box27686_5_gram729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram729_run0 0 0 1 7 (-51654193053204) false).map Grid.toRows)
private def box27686_5_gram729_left : Option (Grid 12) := box27686_5_gram729_leftRows.map Grid.ofRows
private theorem box27686_5_gram729_left_eq : splitChild? row27686Orientation.signs box27686_5_gram729_run0 0 0 1 7 (-51654193053204) false = box27686_5_gram729_left := by decide +kernel

private def box27686_5_gram729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram729_run0 0 0 1 7 (-51654193053204) true).map Grid.toRows)
private def box27686_5_gram729_right : Option (Grid 12) := box27686_5_gram729_rightRows.map Grid.ofRows
private theorem box27686_5_gram729_right_eq : splitChild? row27686Orientation.signs box27686_5_gram729_run0 0 0 1 7 (-51654193053204) true = box27686_5_gram729_right := by decide +kernel

private def box27686_5_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram729_left.bind (run row27686Orientation.signs 32 0x7691768196719761974197317621914086b996b898b661a587a390a32173914396719741a34197314031a6218621762132a0a940984084a743a787a3a2732173a07380739143a072a471a37143717031))).map Grid.toRows)
private def box27686_5_gram730_run0 : Option (Grid 12) := box27686_5_gram730_run0Rows.map Grid.ofRows
private theorem box27686_5_gram730_run0_eq : (box27686_5_gram729_left.bind (run row27686Orientation.signs 32 0x7691768196719761974197317621914086b996b898b661a587a390a32173914396719741a34197314031a6218621762132a0a940984084a743a787a3a2732173a07380739143a072a471a37143717031)) = box27686_5_gram730_run0 := by decide +kernel

private def box27686_5_gram730_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram730_run0.bind (run row27686Orientation.signs 8 0x76917681967197619741973176219140))).map Grid.toRows)
private def box27686_5_gram730_run32 : Option (Grid 12) := box27686_5_gram730_run32Rows.map Grid.ofRows
private theorem box27686_5_gram730_run32_eq : (box27686_5_gram730_run0.bind (run row27686Orientation.signs 8 0x76917681967197619741973176219140)) = box27686_5_gram730_run32 := by decide +kernel

private theorem box27686_5_gram730_run : box27686_5_gram729_left.bind (run row27686Orientation.signs 40 0x7691768196719761974197317621914086b996b898b661a587a390a32173914396719741a34197314031a6218621762132a0a940984084a743a787a3a2732173a07380739143a072a471a37143717031) = box27686_5_gram730_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x7691768196719761974197317621914086b996b898b661a587a390a32173914396719741a34197314031a6218621762132a0a940984084a743a787a3a2732173a07380739143a072a471a37143717031 box27686_5_gram730_run0_eq (box27686_5_gram730_run32_eq)

def box27686_5_gram730 : Tree 12 := .close 40 0x7691768196719761974197317621914086b996b898b661a587a390a32173914396719741a34197314031a6218621762132a0a940984084a743a787a3a2732173a07380739143a072a471a37143717031
private theorem box27686_5_gram730_checked : box27686_5_gram730.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram729_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram730_run (by decide +kernel)

private def box27686_5_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram729_right.bind (run row27686Orientation.signs 32 0x6431649063b9b39898b661a590a3a69360529671867164716371a0519731503140317621a94098402130321084a7617587a352732173a073807350739143a07287a175a1a471a3715371437170317621))).map Grid.toRows)
private def box27686_5_gram731_run0 : Option (Grid 12) := box27686_5_gram731_run0Rows.map Grid.ofRows
private theorem box27686_5_gram731_run0_eq : (box27686_5_gram729_right.bind (run row27686Orientation.signs 32 0x6431649063b9b39898b661a590a3a69360529671867164716371a0519731503140317621a94098402130321084a7617587a352732173a073807350739143a07287a175a1a471a3715371437170317621)) = box27686_5_gram731_run0 := by decide +kernel

private def box27686_5_gram731_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram731_run0.bind (run row27686Orientation.signs 8 0x6431649063b9b39898b661a590a3a693))).map Grid.toRows)
private def box27686_5_gram731_run32 : Option (Grid 12) := box27686_5_gram731_run32Rows.map Grid.ofRows
private theorem box27686_5_gram731_run32_eq : (box27686_5_gram731_run0.bind (run row27686Orientation.signs 8 0x6431649063b9b39898b661a590a3a693)) = box27686_5_gram731_run32 := by decide +kernel

private theorem box27686_5_gram731_run : box27686_5_gram729_right.bind (run row27686Orientation.signs 40 0x6431649063b9b39898b661a590a3a69360529671867164716371a0519731503140317621a94098402130321084a7617587a352732173a073807350739143a07287a175a1a471a3715371437170317621) = box27686_5_gram731_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x6431649063b9b39898b661a590a3a69360529671867164716371a0519731503140317621a94098402130321084a7617587a352732173a073807350739143a07287a175a1a471a3715371437170317621 box27686_5_gram731_run0_eq (box27686_5_gram731_run32_eq)

def box27686_5_gram731 : Tree 12 := .close 40 0x6431649063b9b39898b661a590a3a69360529671867164716371a0519731503140317621a94098402130321084a7617587a352732173a073807350739143a07287a175a1a471a3715371437170317621
private theorem box27686_5_gram731_checked : box27686_5_gram731.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram729_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram731_run (by decide +kernel)

def box27686_5_gram729 : Tree 12 := .split 19 0x8261a6518621914061a58273a6514031a62143a761a587a3a27387a1a471a371a62121303210 1 7 (-51654193053204) box27686_5_gram730 box27686_5_gram731
private theorem box27686_5_gram729_checked : box27686_5_gram729.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram725_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram729_run box27686_5_gram729_left_eq box27686_5_gram729_right_eq box27686_5_gram730_checked box27686_5_gram731_checked

def box27686_5_gram725 : Tree 12 := .split 20 0x61a5a2732173213032102173a6537653635221303210527321736372213032102173a37153714371 1 10 (145956960933885) box27686_5_gram726 box27686_5_gram729
private theorem box27686_5_gram725_checked : box27686_5_gram725.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram724_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram725_run box27686_5_gram725_left_eq box27686_5_gram725_right_eq box27686_5_gram726_checked box27686_5_gram729_checked

private def box27686_5_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram724_right.bind (run row27686Orientation.signs 11 0x21732130321021732130321021735073a07243717031))).map Grid.toRows)
private def box27686_5_gram732_run0 : Option (Grid 12) := box27686_5_gram732_run0Rows.map Grid.ofRows
private theorem box27686_5_gram732_run0_eq : (box27686_5_gram724_right.bind (run row27686Orientation.signs 11 0x21732130321021732130321021735073a07243717031)) = box27686_5_gram732_run0 := by decide +kernel

private theorem box27686_5_gram732_run : box27686_5_gram724_right.bind (run row27686Orientation.signs 11 0x21732130321021732130321021735073a07243717031) = box27686_5_gram732_run0 :=
  box27686_5_gram732_run0_eq

private def box27686_5_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram732_run0 0 0 1 10 (145956960933885) false).map Grid.toRows)
private def box27686_5_gram732_left : Option (Grid 12) := box27686_5_gram732_leftRows.map Grid.ofRows
private theorem box27686_5_gram732_left_eq : splitChild? row27686Orientation.signs box27686_5_gram732_run0 0 0 1 10 (145956960933885) false = box27686_5_gram732_left := by decide +kernel

private def box27686_5_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram732_run0 0 0 1 10 (145956960933885) true).map Grid.toRows)
private def box27686_5_gram732_right : Option (Grid 12) := box27686_5_gram732_rightRows.map Grid.ofRows
private theorem box27686_5_gram732_right_eq : splitChild? row27686Orientation.signs box27686_5_gram732_run0 0 0 1 10 (145956960933885) true = box27686_5_gram732_right := by decide +kernel

private def box27686_5_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram732_left.bind (run row27686Orientation.signs 11 0x6372527376a253713210a27387a175a1a37121303210))).map Grid.toRows)
private def box27686_5_gram733_run0 : Option (Grid 12) := box27686_5_gram733_run0Rows.map Grid.ofRows
private theorem box27686_5_gram733_run0_eq : (box27686_5_gram732_left.bind (run row27686Orientation.signs 11 0x6372527376a253713210a27387a175a1a37121303210)) = box27686_5_gram733_run0 := by decide +kernel

private theorem box27686_5_gram733_run : box27686_5_gram732_left.bind (run row27686Orientation.signs 11 0x6372527376a253713210a27387a175a1a37121303210) = box27686_5_gram733_run0 :=
  box27686_5_gram733_run0_eq

private def box27686_5_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram733_run0 0 0 1 7 (-51654193053204) false).map Grid.toRows)
private def box27686_5_gram733_left : Option (Grid 12) := box27686_5_gram733_leftRows.map Grid.ofRows
private theorem box27686_5_gram733_left_eq : splitChild? row27686Orientation.signs box27686_5_gram733_run0 0 0 1 7 (-51654193053204) false = box27686_5_gram733_left := by decide +kernel

private def box27686_5_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram733_run0 0 0 1 7 (-51654193053204) true).map Grid.toRows)
private def box27686_5_gram733_right : Option (Grid 12) := box27686_5_gram733_rightRows.map Grid.ofRows
private theorem box27686_5_gram733_right_eq : splitChild? row27686Orientation.signs box27686_5_gram733_run0 0 0 1 7 (-51654193053204) true = box27686_5_gram733_right := by decide +kernel

private def box27686_5_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram733_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6637596719741862176219840914061a584939783827321738073914384714031a62132a0984084a743a761a587a380a3a2732173a073a6537653a072635275a1a471a37153717031))).map Grid.toRows)
private def box27686_5_gram734_run0 : Option (Grid 12) := box27686_5_gram734_run0Rows.map Grid.ofRows
private theorem box27686_5_gram734_run0_eq : (box27686_5_gram733_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6637596719741862176219840914061a584939783827321738073914384714031a62132a0984084a743a761a587a380a3a2732173a073a6537653a072635275a1a471a37153717031)) = box27686_5_gram734_run0 := by decide +kernel

private def box27686_5_gram734_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram734_run0.bind (run row27686Orientation.signs 7 0x63b8b39898b66375967197418621))).map Grid.toRows)
private def box27686_5_gram734_run32 : Option (Grid 12) := box27686_5_gram734_run32Rows.map Grid.ofRows
private theorem box27686_5_gram734_run32_eq : (box27686_5_gram734_run0.bind (run row27686Orientation.signs 7 0x63b8b39898b66375967197418621)) = box27686_5_gram734_run32 := by decide +kernel

private theorem box27686_5_gram734_run : box27686_5_gram733_left.bind (run row27686Orientation.signs 39 0x63b8b39898b6637596719741862176219840914061a584939783827321738073914384714031a62132a0984084a743a761a587a380a3a2732173a073a6537653a072635275a1a471a37153717031) = box27686_5_gram734_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63b8b39898b6637596719741862176219840914061a584939783827321738073914384714031a62132a0984084a743a761a587a380a3a2732173a073a6537653a072635275a1a471a37153717031 box27686_5_gram734_run0_eq (box27686_5_gram734_run32_eq)

def box27686_5_gram734 : Tree 12 := .close 39 0x63b8b39898b6637596719741862176219840914061a584939783827321738073914384714031a62132a0984084a743a761a587a380a3a2732173a073a6537653a072635275a1a471a37153717031
private theorem box27686_5_gram734_checked : box27686_5_gram734.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram733_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram734_run (by decide +kernel)

private def box27686_5_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram733_right.bind (run row27686Orientation.signs 32 0x96b898b696719731862176219840914061a58273817321738073705150314031a62132a02130321084a743a761a587a3a2732173a0735073a6539143a072635287a1a471a371537143717031))).map Grid.toRows)
private def box27686_5_gram735_run0 : Option (Grid 12) := box27686_5_gram735_run0Rows.map Grid.ofRows
private theorem box27686_5_gram735_run0_eq : (box27686_5_gram733_right.bind (run row27686Orientation.signs 32 0x96b898b696719731862176219840914061a58273817321738073705150314031a62132a02130321084a743a761a587a3a2732173a0735073a6539143a072635287a1a471a371537143717031)) = box27686_5_gram735_run0 := by decide +kernel

private def box27686_5_gram735_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram735_run0.bind (run row27686Orientation.signs 6 0x96b898b69671973186217621))).map Grid.toRows)
private def box27686_5_gram735_run32 : Option (Grid 12) := box27686_5_gram735_run32Rows.map Grid.ofRows
private theorem box27686_5_gram735_run32_eq : (box27686_5_gram735_run0.bind (run row27686Orientation.signs 6 0x96b898b69671973186217621)) = box27686_5_gram735_run32 := by decide +kernel

private theorem box27686_5_gram735_run : box27686_5_gram733_right.bind (run row27686Orientation.signs 38 0x96b898b696719731862176219840914061a58273817321738073705150314031a62132a02130321084a743a761a587a3a2732173a0735073a6539143a072635287a1a471a371537143717031) = box27686_5_gram735_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x96b898b696719731862176219840914061a58273817321738073705150314031a62132a02130321084a743a761a587a3a2732173a0735073a6539143a072635287a1a471a371537143717031 box27686_5_gram735_run0_eq (box27686_5_gram735_run32_eq)

def box27686_5_gram735 : Tree 12 := .close 38 0x96b898b696719731862176219840914061a58273817321738073705150314031a62132a02130321084a743a761a587a3a2732173a0735073a6539143a072635287a1a471a371537143717031
private theorem box27686_5_gram735_checked : box27686_5_gram735.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram733_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram735_run (by decide +kernel)

def box27686_5_gram733 : Tree 12 := .split 11 0x6372527376a253713210a27387a175a1a37121303210 1 7 (-51654193053204) box27686_5_gram734 box27686_5_gram735
private theorem box27686_5_gram733_checked : box27686_5_gram733.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram732_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram733_run box27686_5_gram733_left_eq box27686_5_gram733_right_eq box27686_5_gram734_checked box27686_5_gram735_checked

private def box27686_5_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram732_right.bind (run row27686Orientation.signs 32 0xa65161a58273a651a62132a0213061a5a273a62132a061a5a273a62132a061a5a27332a0a273a62132a0213061a5a27376a282a1a051217350737051503132a09140a2735371a051403132a043a7a67587a3a2735073637287a175a1a471a371a0513210))).map Grid.toRows)
private def box27686_5_gram736_run0 : Option (Grid 12) := box27686_5_gram736_run0Rows.map Grid.ofRows
private theorem box27686_5_gram736_run0_eq : (box27686_5_gram732_right.bind (run row27686Orientation.signs 32 0xa65161a58273a651a62132a0213061a5a273a62132a061a5a273a62132a061a5a27332a0a273a62132a0213061a5a27376a282a1a051217350737051503132a09140a2735371a051403132a043a7a67587a3a2735073637287a175a1a471a371a0513210)) = box27686_5_gram736_run0 := by decide +kernel

private def box27686_5_gram736_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram736_run0.bind (run row27686Orientation.signs 18 0xa65161a58273a651a62132a0213061a5a273a62132a061a5a273a62132a061a5a27332a0))).map Grid.toRows)
private def box27686_5_gram736_run32 : Option (Grid 12) := box27686_5_gram736_run32Rows.map Grid.ofRows
private theorem box27686_5_gram736_run32_eq : (box27686_5_gram736_run0.bind (run row27686Orientation.signs 18 0xa65161a58273a651a62132a0213061a5a273a62132a061a5a273a62132a061a5a27332a0)) = box27686_5_gram736_run32 := by decide +kernel

private theorem box27686_5_gram736_run : box27686_5_gram732_right.bind (run row27686Orientation.signs 50 0xa65161a58273a651a62132a0213061a5a273a62132a061a5a273a62132a061a5a27332a0a273a62132a0213061a5a27376a282a1a051217350737051503132a09140a2735371a051403132a043a7a67587a3a2735073637287a175a1a471a371a0513210) = box27686_5_gram736_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0xa65161a58273a651a62132a0213061a5a273a62132a061a5a273a62132a061a5a27332a0a273a62132a0213061a5a27376a282a1a051217350737051503132a09140a2735371a051403132a043a7a67587a3a2735073637287a175a1a471a371a0513210 box27686_5_gram736_run0_eq (box27686_5_gram736_run32_eq)

private def box27686_5_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram736_run32 0 0 1 7 (-51654193053204) false).map Grid.toRows)
private def box27686_5_gram736_left : Option (Grid 12) := box27686_5_gram736_leftRows.map Grid.ofRows
private theorem box27686_5_gram736_left_eq : splitChild? row27686Orientation.signs box27686_5_gram736_run32 0 0 1 7 (-51654193053204) false = box27686_5_gram736_left := by decide +kernel

private def box27686_5_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram736_run32 0 0 1 7 (-51654193053204) true).map Grid.toRows)
private def box27686_5_gram736_right : Option (Grid 12) := box27686_5_gram736_rightRows.map Grid.ofRows
private theorem box27686_5_gram736_right_eq : splitChild? row27686Orientation.signs box27686_5_gram736_run32 0 0 1 7 (-51654193053204) true = box27686_5_gram736_right := by decide +kernel

private def box27686_5_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram736_left.bind (run row27686Orientation.signs 32 0x958798b6957696a586a597a387a395a375a3a693a9838573a3829562873296718571637187618261a65197419731762192a032a0a9409840914086b984a721a798b661a587a392a390a3a2738273527321738073914396715371a0519741a341973150314031a6218621762132a0a940984084a743a787a3a2732173a07380739143a07275a1a471a371537143717031))).map Grid.toRows)
private def box27686_5_gram737_run0 : Option (Grid 12) := box27686_5_gram737_run0Rows.map Grid.ofRows
private theorem box27686_5_gram737_run0_eq : (box27686_5_gram736_left.bind (run row27686Orientation.signs 32 0x958798b6957696a586a597a387a395a375a3a693a9838573a3829562873296718571637187618261a65197419731762192a032a0a9409840914086b984a721a798b661a587a392a390a3a2738273527321738073914396715371a0519741a341973150314031a6218621762132a0a940984084a743a787a3a2732173a07380739143a07275a1a471a371537143717031)) = box27686_5_gram737_run0 := by decide +kernel

private def box27686_5_gram737_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram737_run0.bind (run row27686Orientation.signs 32 0x958798b6957696a586a597a387a395a375a3a693a9838573a3829562873296718571637187618261a65197419731762192a032a0a9409840914086b984a721a798b661a587a392a390a3a27382735273))).map Grid.toRows)
private def box27686_5_gram737_run32 : Option (Grid 12) := box27686_5_gram737_run32Rows.map Grid.ofRows
private theorem box27686_5_gram737_run32_eq : (box27686_5_gram737_run0.bind (run row27686Orientation.signs 32 0x958798b6957696a586a597a387a395a375a3a693a9838573a3829562873296718571637187618261a65197419731762192a032a0a9409840914086b984a721a798b661a587a392a390a3a27382735273)) = box27686_5_gram737_run32 := by decide +kernel

private def box27686_5_gram737_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram737_run32.bind (run row27686Orientation.signs 8 0x958798b6957696a586a597a387a395a3))).map Grid.toRows)
private def box27686_5_gram737_run64 : Option (Grid 12) := box27686_5_gram737_run64Rows.map Grid.ofRows
private theorem box27686_5_gram737_run64_eq : (box27686_5_gram737_run32.bind (run row27686Orientation.signs 8 0x958798b6957696a586a597a387a395a3)) = box27686_5_gram737_run64 := by decide +kernel

private theorem box27686_5_gram737_run : box27686_5_gram736_left.bind (run row27686Orientation.signs 72 0x958798b6957696a586a597a387a395a375a3a693a9838573a3829562873296718571637187618261a65197419731762192a032a0a9409840914086b984a721a798b661a587a392a390a3a2738273527321738073914396715371a0519741a341973150314031a6218621762132a0a940984084a743a787a3a2732173a07380739143a07275a1a471a371537143717031) = box27686_5_gram737_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x958798b6957696a586a597a387a395a375a3a693a9838573a3829562873296718571637187618261a65197419731762192a032a0a9409840914086b984a721a798b661a587a392a390a3a2738273527321738073914396715371a0519741a341973150314031a6218621762132a0a940984084a743a787a3a2732173a07380739143a07275a1a471a371537143717031 box27686_5_gram737_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x958798b6957696a586a597a387a395a375a3a693a9838573a3829562873296718571637187618261a65197419731762192a032a0a9409840914086b984a721a798b661a587a392a390a3a27382735273 box27686_5_gram737_run32_eq (box27686_5_gram737_run64_eq))

def box27686_5_gram737 : Tree 12 := .close 72 0x958798b6957696a586a597a387a395a375a3a693a9838573a3829562873296718571637187618261a65197419731762192a032a0a9409840914086b984a721a798b661a587a392a390a3a2738273527321738073914396715371a0519741a341973150314031a6218621762132a0a940984084a743a787a3a2732173a07380739143a07275a1a471a371537143717031
private theorem box27686_5_gram737_checked : box27686_5_gram737.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram736_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram737_run (by decide +kernel)

private def box27686_5_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram736_right.bind (run row27686Orientation.signs 32 0x218686a581a561a585a382a3a6938573a2732173a382a3728261632182a032a0a94086b921a798b66375617587a390a380a3a2732173a3729671867197314031762132a0a94098402130321084a721a7617587a3a273a07380739143a07287a175a1a471a37153714371705170317621))).map Grid.toRows)
private def box27686_5_gram738_run0 : Option (Grid 12) := box27686_5_gram738_run0Rows.map Grid.ofRows
private theorem box27686_5_gram738_run0_eq : (box27686_5_gram736_right.bind (run row27686Orientation.signs 32 0x218686a581a561a585a382a3a6938573a2732173a382a3728261632182a032a0a94086b921a798b66375617587a390a380a3a2732173a3729671867197314031762132a0a94098402130321084a721a7617587a3a273a07380739143a07287a175a1a471a37153714371705170317621)) = box27686_5_gram738_run0 := by decide +kernel

private def box27686_5_gram738_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram738_run0.bind (run row27686Orientation.signs 24 0x218686a581a561a585a382a3a6938573a2732173a382a3728261632182a032a0a94086b921a798b66375617587a390a3))).map Grid.toRows)
private def box27686_5_gram738_run32 : Option (Grid 12) := box27686_5_gram738_run32Rows.map Grid.ofRows
private theorem box27686_5_gram738_run32_eq : (box27686_5_gram738_run0.bind (run row27686Orientation.signs 24 0x218686a581a561a585a382a3a6938573a2732173a382a3728261632182a032a0a94086b921a798b66375617587a390a3)) = box27686_5_gram738_run32 := by decide +kernel

private theorem box27686_5_gram738_run : box27686_5_gram736_right.bind (run row27686Orientation.signs 56 0x218686a581a561a585a382a3a6938573a2732173a382a3728261632182a032a0a94086b921a798b66375617587a390a380a3a2732173a3729671867197314031762132a0a94098402130321084a721a7617587a3a273a07380739143a07287a175a1a471a37153714371705170317621) = box27686_5_gram738_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x218686a581a561a585a382a3a6938573a2732173a382a3728261632182a032a0a94086b921a798b66375617587a390a380a3a2732173a3729671867197314031762132a0a94098402130321084a721a7617587a3a273a07380739143a07287a175a1a471a37153714371705170317621 box27686_5_gram738_run0_eq (box27686_5_gram738_run32_eq)

def box27686_5_gram738 : Tree 12 := .close 56 0x218686a581a561a585a382a3a6938573a2732173a382a3728261632182a032a0a94086b921a798b66375617587a390a380a3a2732173a3729671867197314031762132a0a94098402130321084a721a7617587a3a273a07380739143a07287a175a1a471a37153714371705170317621
private theorem box27686_5_gram738_checked : box27686_5_gram738.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram736_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram738_run (by decide +kernel)

def box27686_5_gram736 : Tree 12 := .split 50 0xa65161a58273a651a62132a0213061a5a273a62132a061a5a273a62132a061a5a27332a0a273a62132a0213061a5a27376a282a1a051217350737051503132a09140a2735371a051403132a043a7a67587a3a2735073637287a175a1a471a371a0513210 1 7 (-51654193053204) box27686_5_gram737 box27686_5_gram738
private theorem box27686_5_gram736_checked : box27686_5_gram736.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram732_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram736_run box27686_5_gram736_left_eq box27686_5_gram736_right_eq box27686_5_gram737_checked box27686_5_gram738_checked

def box27686_5_gram732 : Tree 12 := .split 11 0x21732130321021732130321021735073a07243717031 1 10 (145956960933885) box27686_5_gram733 box27686_5_gram736
private theorem box27686_5_gram732_checked : box27686_5_gram732.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram724_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram732_run box27686_5_gram732_left_eq box27686_5_gram732_right_eq box27686_5_gram733_checked box27686_5_gram736_checked

def box27686_5_gram724 : Tree 12 := .split 3 0x437575a154a1 3 7 (47725812163475) box27686_5_gram725 box27686_5_gram732
private theorem box27686_5_gram724_checked : box27686_5_gram724.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram716_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram724_run box27686_5_gram724_left_eq box27686_5_gram724_right_eq box27686_5_gram725_checked box27686_5_gram732_checked

def box27686_5_gram716 : Tree 12 := .split 4 0x3210923021303210 1 10 (134169114948800) box27686_5_gram717 box27686_5_gram724
theorem box27686_5_gram716_checked : box27686_5_gram716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram715_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram716_run box27686_5_gram716_left_eq box27686_5_gram716_right_eq box27686_5_gram717_checked box27686_5_gram724_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
