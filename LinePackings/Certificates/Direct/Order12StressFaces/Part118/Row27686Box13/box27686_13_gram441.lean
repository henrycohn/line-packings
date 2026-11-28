module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_13_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram425_right.bind (run row27686Orientation.signs 32 0x2130321061a5a2732173a653635254a173a12130632032105273a173217360525031923021303210a97475a352a350a3a27352732173a07373a1a471a371537195419731a0312130321075a371a3a173217354a173a1a4715471a37121303210))).map Grid.toRows)
private def box27686_13_gram441_run0 : Option (Grid 12) := box27686_13_gram441_run0Rows.map Grid.ofRows
private theorem box27686_13_gram441_run0_eq : (box27686_13_gram425_right.bind (run row27686Orientation.signs 32 0x2130321061a5a2732173a653635254a173a12130632032105273a173217360525031923021303210a97475a352a350a3a27352732173a07373a1a471a371537195419731a0312130321075a371a3a173217354a173a1a4715471a37121303210)) = box27686_13_gram441_run0 := by decide +kernel

private def box27686_13_gram441_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram441_run0.bind (run row27686Orientation.signs 16 0x2130321061a5a2732173a653635254a173a12130632032105273a17321736052))).map Grid.toRows)
private def box27686_13_gram441_run32 : Option (Grid 12) := box27686_13_gram441_run32Rows.map Grid.ofRows
private theorem box27686_13_gram441_run32_eq : (box27686_13_gram441_run0.bind (run row27686Orientation.signs 16 0x2130321061a5a2732173a653635254a173a12130632032105273a17321736052)) = box27686_13_gram441_run32 := by decide +kernel

private theorem box27686_13_gram441_run : box27686_13_gram425_right.bind (run row27686Orientation.signs 48 0x2130321061a5a2732173a653635254a173a12130632032105273a173217360525031923021303210a97475a352a350a3a27352732173a07373a1a471a371537195419731a0312130321075a371a3a173217354a173a1a4715471a37121303210) = box27686_13_gram441_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x2130321061a5a2732173a653635254a173a12130632032105273a173217360525031923021303210a97475a352a350a3a27352732173a07373a1a471a371537195419731a0312130321075a371a3a173217354a173a1a4715471a37121303210 box27686_13_gram441_run0_eq (box27686_13_gram441_run32_eq)

private def box27686_13_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram441_run32 0 0 3 7 (-6254783405612) false).map Grid.toRows)
private def box27686_13_gram441_left : Option (Grid 12) := box27686_13_gram441_leftRows.map Grid.ofRows
private theorem box27686_13_gram441_left_eq : splitChild? row27686Orientation.signs box27686_13_gram441_run32 0 0 3 7 (-6254783405612) false = box27686_13_gram441_left := by decide +kernel

private def box27686_13_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram441_run32 0 0 3 7 (-6254783405612) true).map Grid.toRows)
private def box27686_13_gram441_right : Option (Grid 12) := box27686_13_gram441_rightRows.map Grid.ofRows
private theorem box27686_13_gram441_right_eq : splitChild? row27686Orientation.signs box27686_13_gram441_run32 0 0 3 7 (-6254783405612) true = box27686_13_gram441_right := by decide +kernel

private def box27686_13_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram441_left.bind (run row27686Orientation.signs 32 0x765475a3649354936372956264715471a3717621732192a0a94021309610321064756375617575a392a352a390a3a27352732173a073a9539543914364726072605276327032a4715471a3715371437142714231a031703150314031762173216321a9402130321061a5437575a352a371a3a273a1732173a073a65376a27132a37153717031632121303210))).map Grid.toRows)
private def box27686_13_gram442_run0 : Option (Grid 12) := box27686_13_gram442_run0Rows.map Grid.ofRows
private theorem box27686_13_gram442_run0_eq : (box27686_13_gram441_left.bind (run row27686Orientation.signs 32 0x765475a3649354936372956264715471a3717621732192a0a94021309610321064756375617575a392a352a390a3a27352732173a073a9539543914364726072605276327032a4715471a3715371437142714231a031703150314031762173216321a9402130321061a5437575a352a371a3a273a1732173a073a65376a27132a37153717031632121303210)) = box27686_13_gram442_run0 := by decide +kernel

private def box27686_13_gram442_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram442_run0.bind (run row27686Orientation.signs 32 0x765475a3649354936372956264715471a3717621732192a0a94021309610321064756375617575a392a352a390a3a27352732173a073a9539543914364726072605276327032a4715471a371))).map Grid.toRows)
private def box27686_13_gram442_run32 : Option (Grid 12) := box27686_13_gram442_run32Rows.map Grid.ofRows
private theorem box27686_13_gram442_run32_eq : (box27686_13_gram442_run0.bind (run row27686Orientation.signs 32 0x765475a3649354936372956264715471a3717621732192a0a94021309610321064756375617575a392a352a390a3a27352732173a073a9539543914364726072605276327032a4715471a371)) = box27686_13_gram442_run32 := by decide +kernel

private def box27686_13_gram442_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram442_run32.bind (run row27686Orientation.signs 6 0x765475a36493549363729562))).map Grid.toRows)
private def box27686_13_gram442_run64 : Option (Grid 12) := box27686_13_gram442_run64Rows.map Grid.ofRows
private theorem box27686_13_gram442_run64_eq : (box27686_13_gram442_run32.bind (run row27686Orientation.signs 6 0x765475a36493549363729562)) = box27686_13_gram442_run64 := by decide +kernel

private theorem box27686_13_gram442_run : box27686_13_gram441_left.bind (run row27686Orientation.signs 70 0x765475a3649354936372956264715471a3717621732192a0a94021309610321064756375617575a392a352a390a3a27352732173a073a9539543914364726072605276327032a4715471a3715371437142714231a031703150314031762173216321a9402130321061a5437575a352a371a3a273a1732173a073a65376a27132a37153717031632121303210) = box27686_13_gram442_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x765475a3649354936372956264715471a3717621732192a0a94021309610321064756375617575a392a352a390a3a27352732173a073a9539543914364726072605276327032a4715471a3715371437142714231a031703150314031762173216321a9402130321061a5437575a352a371a3a273a1732173a073a65376a27132a37153717031632121303210 box27686_13_gram442_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x765475a3649354936372956264715471a3717621732192a0a94021309610321064756375617575a392a352a390a3a27352732173a073a9539543914364726072605276327032a4715471a371 box27686_13_gram442_run32_eq (box27686_13_gram442_run64_eq))

def box27686_13_gram442 : Tree 12 := .close 70 0x765475a3649354936372956264715471a3717621732192a0a94021309610321064756375617575a392a352a390a3a27352732173a073a9539543914364726072605276327032a4715471a3715371437142714231a031703150314031762173216321a9402130321061a5437575a352a371a3a273a1732173a073a65376a27132a37153717031632121303210
private theorem box27686_13_gram442_checked : box27686_13_gram442.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram441_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram442_run (by decide +kernel)

private def box27686_13_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram441_right.bind (run row27686Orientation.signs 31 0x87a375a32130321043a761a52173a13271327032a3715371a6212130321061a52173a6212130321061a5a273a17321732130321021732130321021737653))).map Grid.toRows)
private def box27686_13_gram443_run0 : Option (Grid 12) := box27686_13_gram443_run0Rows.map Grid.ofRows
private theorem box27686_13_gram443_run0_eq : (box27686_13_gram441_right.bind (run row27686Orientation.signs 31 0x87a375a32130321043a761a52173a13271327032a3715371a6212130321061a52173a6212130321061a5a273a17321732130321021732130321021737653)) = box27686_13_gram443_run0 := by decide +kernel

private theorem box27686_13_gram443_run : box27686_13_gram441_right.bind (run row27686Orientation.signs 31 0x87a375a32130321043a761a52173a13271327032a3715371a6212130321061a52173a6212130321061a5a273a17321732130321021732130321021737653) = box27686_13_gram443_run0 :=
  box27686_13_gram443_run0_eq

private def box27686_13_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram443_run0 0 0 1 7 (-51835832544418) false).map Grid.toRows)
private def box27686_13_gram443_left : Option (Grid 12) := box27686_13_gram443_leftRows.map Grid.ofRows
private theorem box27686_13_gram443_left_eq : splitChild? row27686Orientation.signs box27686_13_gram443_run0 0 0 1 7 (-51835832544418) false = box27686_13_gram443_left := by decide +kernel

private def box27686_13_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram443_run0 0 0 1 7 (-51835832544418) true).map Grid.toRows)
private def box27686_13_gram443_right : Option (Grid 12) := box27686_13_gram443_rightRows.map Grid.ofRows
private theorem box27686_13_gram443_right_eq : splitChild? row27686Orientation.signs box27686_13_gram443_run0 0 0 1 7 (-51835832544418) true = box27686_13_gram443_right := by decide +kernel

private def box27686_13_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram443_left.bind (run row27686Orientation.signs 32 0x92a3a94090a36052763250315021a9409610637590a352739143607253714031a94043a775a390a3a47153716451a0314031a94043a7617575a3a273a173a0736372a4715471a37153714371a031703176216021))).map Grid.toRows)
private def box27686_13_gram444_run0 : Option (Grid 12) := box27686_13_gram444_run0Rows.map Grid.ofRows
private theorem box27686_13_gram444_run0_eq : (box27686_13_gram443_left.bind (run row27686Orientation.signs 32 0x92a3a94090a36052763250315021a9409610637590a352739143607253714031a94043a775a390a3a47153716451a0314031a94043a7617575a3a273a173a0736372a4715471a37153714371a031703176216021)) = box27686_13_gram444_run0 := by decide +kernel

private def box27686_13_gram444_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram444_run0.bind (run row27686Orientation.signs 10 0x92a3a94090a36052763250315021a94096106375))).map Grid.toRows)
private def box27686_13_gram444_run32 : Option (Grid 12) := box27686_13_gram444_run32Rows.map Grid.ofRows
private theorem box27686_13_gram444_run32_eq : (box27686_13_gram444_run0.bind (run row27686Orientation.signs 10 0x92a3a94090a36052763250315021a94096106375)) = box27686_13_gram444_run32 := by decide +kernel

private theorem box27686_13_gram444_run : box27686_13_gram443_left.bind (run row27686Orientation.signs 42 0x92a3a94090a36052763250315021a9409610637590a352739143607253714031a94043a775a390a3a47153716451a0314031a94043a7617575a3a273a173a0736372a4715471a37153714371a031703176216021) = box27686_13_gram444_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x92a3a94090a36052763250315021a9409610637590a352739143607253714031a94043a775a390a3a47153716451a0314031a94043a7617575a3a273a173a0736372a4715471a37153714371a031703176216021 box27686_13_gram444_run0_eq (box27686_13_gram444_run32_eq)

private def box27686_13_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram444_run32 0 0 1 10 (157359375040149) false).map Grid.toRows)
private def box27686_13_gram444_left : Option (Grid 12) := box27686_13_gram444_leftRows.map Grid.ofRows
private theorem box27686_13_gram444_left_eq : splitChild? row27686Orientation.signs box27686_13_gram444_run32 0 0 1 10 (157359375040149) false = box27686_13_gram444_left := by decide +kernel

private def box27686_13_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram444_run32 0 0 1 10 (157359375040149) true).map Grid.toRows)
private def box27686_13_gram444_right : Option (Grid 12) := box27686_13_gram444_rightRows.map Grid.ofRows
private theorem box27686_13_gram444_right_eq : splitChild? row27686Orientation.signs box27686_13_gram444_run32 0 0 1 10 (157359375040149) true = box27686_13_gram444_right := by decide +kernel

private def box27686_13_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram444_left.bind (run row27686Orientation.signs 26 0x7632637176416490961061a5609490a3a693914364926471423140316321602192a0a940961043a761a590a3a471a051a031a621))).map Grid.toRows)
private def box27686_13_gram445_run0 : Option (Grid 12) := box27686_13_gram445_run0Rows.map Grid.ofRows
private theorem box27686_13_gram445_run0_eq : (box27686_13_gram444_left.bind (run row27686Orientation.signs 26 0x7632637176416490961061a5609490a3a693914364926471423140316321602192a0a940961043a761a590a3a471a051a031a621)) = box27686_13_gram445_run0 := by decide +kernel

private theorem box27686_13_gram445_run : box27686_13_gram444_left.bind (run row27686Orientation.signs 26 0x7632637176416490961061a5609490a3a693914364926471423140316321602192a0a940961043a761a590a3a471a051a031a621) = box27686_13_gram445_run0 :=
  box27686_13_gram445_run0_eq

def box27686_13_gram445 : Tree 12 := .close 26 0x7632637176416490961061a5609490a3a693914364926471423140316321602192a0a940961043a761a590a3a471a051a031a621
private theorem box27686_13_gram445_checked : box27686_13_gram445.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram444_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram445_run (by decide +kernel)

private def box27686_13_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram444_right.bind (run row27686Orientation.signs 17 0x53625371321063b9b375b79497a375a352a371a321a3b783a273217387a173a1a371))).map Grid.toRows)
private def box27686_13_gram446_run0 : Option (Grid 12) := box27686_13_gram446_run0Rows.map Grid.ofRows
private theorem box27686_13_gram446_run0_eq : (box27686_13_gram444_right.bind (run row27686Orientation.signs 17 0x53625371321063b9b375b79497a375a352a371a321a3b783a273217387a173a1a371)) = box27686_13_gram446_run0 := by decide +kernel

private theorem box27686_13_gram446_run : box27686_13_gram444_right.bind (run row27686Orientation.signs 17 0x53625371321063b9b375b79497a375a352a371a321a3b783a273217387a173a1a371) = box27686_13_gram446_run0 :=
  box27686_13_gram446_run0_eq

def box27686_13_gram446 : Tree 12 := .close 17 0x53625371321063b9b375b79497a375a352a371a321a3b783a273217387a173a1a371
private theorem box27686_13_gram446_checked : box27686_13_gram446.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram444_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram446_run (by decide +kernel)

def box27686_13_gram444 : Tree 12 := .split 42 0x92a3a94090a36052763250315021a9409610637590a352739143607253714031a94043a775a390a3a47153716451a0314031a94043a7617575a3a273a173a0736372a4715471a37153714371a031703176216021 1 10 (157359375040149) box27686_13_gram445 box27686_13_gram446
private theorem box27686_13_gram444_checked : box27686_13_gram444.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram443_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram444_run box27686_13_gram444_left_eq box27686_13_gram444_right_eq box27686_13_gram445_checked box27686_13_gram446_checked

private def box27686_13_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram443_right.bind (run row27686Orientation.signs 32 0x765475a3649376539643763264715471a371537143717321213071209610321063b843a76475b3756375617575a3b783217391436072b762763287a18671a4715471a3716371537143716451703176217321))).map Grid.toRows)
private def box27686_13_gram447_run0 : Option (Grid 12) := box27686_13_gram447_run0Rows.map Grid.ofRows
private theorem box27686_13_gram447_run0_eq : (box27686_13_gram443_right.bind (run row27686Orientation.signs 32 0x765475a3649376539643763264715471a371537143717321213071209610321063b843a76475b3756375617575a3b783217391436072b762763287a18671a4715471a3716371537143716451703176217321)) = box27686_13_gram447_run0 := by decide +kernel

private def box27686_13_gram447_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram447_run0.bind (run row27686Orientation.signs 9 0x765475a3649376539643763264715471a371))).map Grid.toRows)
private def box27686_13_gram447_run32 : Option (Grid 12) := box27686_13_gram447_run32Rows.map Grid.ofRows
private theorem box27686_13_gram447_run32_eq : (box27686_13_gram447_run0.bind (run row27686Orientation.signs 9 0x765475a3649376539643763264715471a371)) = box27686_13_gram447_run32 := by decide +kernel

private theorem box27686_13_gram447_run : box27686_13_gram443_right.bind (run row27686Orientation.signs 41 0x765475a3649376539643763264715471a371537143717321213071209610321063b843a76475b3756375617575a3b783217391436072b762763287a18671a4715471a3716371537143716451703176217321) = box27686_13_gram447_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x765475a3649376539643763264715471a371537143717321213071209610321063b843a76475b3756375617575a3b783217391436072b762763287a18671a4715471a3716371537143716451703176217321 box27686_13_gram447_run0_eq (box27686_13_gram447_run32_eq)

def box27686_13_gram447 : Tree 12 := .close 41 0x765475a3649376539643763264715471a371537143717321213071209610321063b843a76475b3756375617575a3b783217391436072b762763287a18671a4715471a3716371537143716451703176217321
private theorem box27686_13_gram447_checked : box27686_13_gram447.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram443_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram447_run (by decide +kernel)

def box27686_13_gram443 : Tree 12 := .split 31 0x87a375a32130321043a761a52173a13271327032a3715371a6212130321061a52173a6212130321061a5a273a17321732130321021732130321021737653 1 7 (-51835832544418) box27686_13_gram444 box27686_13_gram447
private theorem box27686_13_gram443_checked : box27686_13_gram443.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram441_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram443_run box27686_13_gram443_left_eq box27686_13_gram443_right_eq box27686_13_gram444_checked box27686_13_gram447_checked

def box27686_13_gram441 : Tree 12 := .split 48 0x2130321061a5a2732173a653635254a173a12130632032105273a173217360525031923021303210a97475a352a350a3a27352732173a07373a1a471a371537195419731a0312130321075a371a3a173217354a173a1a4715471a37121303210 3 7 (-6254783405612) box27686_13_gram442 box27686_13_gram443
theorem box27686_13_gram441_checked : box27686_13_gram441.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram425_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram441_run box27686_13_gram441_left_eq box27686_13_gram441_right_eq box27686_13_gram442_checked box27686_13_gram443_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
