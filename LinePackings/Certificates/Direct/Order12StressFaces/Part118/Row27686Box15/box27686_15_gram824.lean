module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram823_left.bind (run row27686Orientation.signs 6 0x978392733270983080737031))).map Grid.toRows)
private def box27686_15_gram824_run0 : Option (Grid 12) := box27686_15_gram824_run0Rows.map Grid.ofRows
private theorem box27686_15_gram824_run0_eq : (box27686_15_gram823_left.bind (run row27686Orientation.signs 6 0x978392733270983080737031)) = box27686_15_gram824_run0 := by decide +kernel

private theorem box27686_15_gram824_run : box27686_15_gram823_left.bind (run row27686Orientation.signs 6 0x978392733270983080737031) = box27686_15_gram824_run0 :=
  box27686_15_gram824_run0_eq

private def box27686_15_gram824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram824_run0 0 0 1 7 (-33254500174424) false).map Grid.toRows)
private def box27686_15_gram824_left : Option (Grid 12) := box27686_15_gram824_leftRows.map Grid.ofRows
private theorem box27686_15_gram824_left_eq : splitChild? row27686Orientation.signs box27686_15_gram824_run0 0 0 1 7 (-33254500174424) false = box27686_15_gram824_left := by decide +kernel

private def box27686_15_gram824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram824_run0 0 0 1 7 (-33254500174424) true).map Grid.toRows)
private def box27686_15_gram824_right : Option (Grid 12) := box27686_15_gram824_rightRows.map Grid.ofRows
private theorem box27686_15_gram824_right_eq : splitChild? row27686Orientation.signs box27686_15_gram824_run0 0 0 1 7 (-33254500174424) true = box27686_15_gram824_right := by decide +kernel

private def box27686_15_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram824_left.bind (run row27686Orientation.signs 32 0x807470b2b07287a1b781b2814081847180318490b198b098b297b1977194917481939783918382738173807387a1b7814081847187419731903192a08490a9809840b198b197917481939783b18391838173807387a1b781408184719731873190318490b1809840b398b098b18491748193b78397839183b08381738073984387a140818471873190318490b398917481939783918391738173807387a198409174849381939783a273817321739843914387a184a14371403184a084903270983084a743a791748173a073807387a1a471a37143717031))).map Grid.toRows)
private def box27686_15_gram825_run0 : Option (Grid 12) := box27686_15_gram825_run0Rows.map Grid.ofRows
private theorem box27686_15_gram825_run0_eq : (box27686_15_gram824_left.bind (run row27686Orientation.signs 32 0x807470b2b07287a1b781b2814081847180318490b198b098b297b1977194917481939783918382738173807387a1b7814081847187419731903192a08490a9809840b198b197917481939783b18391838173807387a1b781408184719731873190318490b1809840b398b098b18491748193b78397839183b08381738073984387a140818471873190318490b398917481939783918391738173807387a198409174849381939783a273817321739843914387a184a14371403184a084903270983084a743a791748173a073807387a1a471a37143717031)) = box27686_15_gram825_run0 := by decide +kernel

private def box27686_15_gram825_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram825_run0.bind (run row27686Orientation.signs 32 0x807470b2b07287a1b781b2814081847180318490b198b098b297b1977194917481939783918382738173807387a1b7814081847187419731903192a08490a9809840b198b197917481939783b18391838173807387a1b781408184719731873190318490b1809840b398b098b18491748193b78397839183b08381738073984387a140818471873190318490b39891748193978391839173))).map Grid.toRows)
private def box27686_15_gram825_run32 : Option (Grid 12) := box27686_15_gram825_run32Rows.map Grid.ofRows
private theorem box27686_15_gram825_run32_eq : (box27686_15_gram825_run0.bind (run row27686Orientation.signs 32 0x807470b2b07287a1b781b2814081847180318490b198b098b297b1977194917481939783918382738173807387a1b7814081847187419731903192a08490a9809840b198b197917481939783b18391838173807387a1b781408184719731873190318490b1809840b398b098b18491748193b78397839183b08381738073984387a140818471873190318490b39891748193978391839173)) = box27686_15_gram825_run32 := by decide +kernel

private def box27686_15_gram825_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram825_run32.bind (run row27686Orientation.signs 32 0x807470b2b07287a1b781b2814081847180318490b198b098b297b1977194917481939783918382738173807387a1b7814081847187419731903192a08490a9809840b198b197917481939783b18391838173807387a1b781))).map Grid.toRows)
private def box27686_15_gram825_run64 : Option (Grid 12) := box27686_15_gram825_run64Rows.map Grid.ofRows
private theorem box27686_15_gram825_run64_eq : (box27686_15_gram825_run32.bind (run row27686Orientation.signs 32 0x807470b2b07287a1b781b2814081847180318490b198b098b297b1977194917481939783918382738173807387a1b7814081847187419731903192a08490a9809840b198b197917481939783b18391838173807387a1b781)) = box27686_15_gram825_run64 := by decide +kernel

private def box27686_15_gram825_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram825_run64.bind (run row27686Orientation.signs 12 0x807470b2b07287a1b781b2814081847180318490b198b098))).map Grid.toRows)
private def box27686_15_gram825_run96 : Option (Grid 12) := box27686_15_gram825_run96Rows.map Grid.ofRows
private theorem box27686_15_gram825_run96_eq : (box27686_15_gram825_run64.bind (run row27686Orientation.signs 12 0x807470b2b07287a1b781b2814081847180318490b198b098)) = box27686_15_gram825_run96 := by decide +kernel

private theorem box27686_15_gram825_run : box27686_15_gram824_left.bind (run row27686Orientation.signs 108 0x807470b2b07287a1b781b2814081847180318490b198b098b297b1977194917481939783918382738173807387a1b7814081847187419731903192a08490a9809840b198b197917481939783b18391838173807387a1b781408184719731873190318490b1809840b398b098b18491748193b78397839183b08381738073984387a140818471873190318490b398917481939783918391738173807387a198409174849381939783a273817321739843914387a184a14371403184a084903270983084a743a791748173a073807387a1a471a37143717031) = box27686_15_gram825_run96 :=
  run_from_eq row27686Orientation.signs 32 76 0x807470b2b07287a1b781b2814081847180318490b198b098b297b1977194917481939783918382738173807387a1b7814081847187419731903192a08490a9809840b198b197917481939783b18391838173807387a1b781408184719731873190318490b1809840b398b098b18491748193b78397839183b08381738073984387a140818471873190318490b398917481939783918391738173807387a198409174849381939783a273817321739843914387a184a14371403184a084903270983084a743a791748173a073807387a1a471a37143717031 box27686_15_gram825_run0_eq (run_from_eq row27686Orientation.signs 32 44 0x807470b2b07287a1b781b2814081847180318490b198b098b297b1977194917481939783918382738173807387a1b7814081847187419731903192a08490a9809840b198b197917481939783b18391838173807387a1b781408184719731873190318490b1809840b398b098b18491748193b78397839183b08381738073984387a140818471873190318490b39891748193978391839173 box27686_15_gram825_run32_eq (run_from_eq row27686Orientation.signs 32 12 0x807470b2b07287a1b781b2814081847180318490b198b098b297b1977194917481939783918382738173807387a1b7814081847187419731903192a08490a9809840b198b197917481939783b18391838173807387a1b781 box27686_15_gram825_run64_eq (box27686_15_gram825_run96_eq)))

def box27686_15_gram825 : Tree 12 := .close 108 0x807470b2b07287a1b781b2814081847180318490b198b098b297b1977194917481939783918382738173807387a1b7814081847187419731903192a08490a9809840b198b197917481939783b18391838173807387a1b781408184719731873190318490b1809840b398b098b18491748193b78397839183b08381738073984387a140818471873190318490b398917481939783918391738173807387a198409174849381939783a273817321739843914387a184a14371403184a084903270983084a743a791748173a073807387a1a471a37143717031
private theorem box27686_15_gram825_checked : box27686_15_gram825.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram824_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram825_run (by decide +kernel)

private def box27686_15_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram824_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_15_gram826_run0 : Option (Grid 12) := box27686_15_gram826_run0Rows.map Grid.ofRows
private theorem box27686_15_gram826_run0_eq : (box27686_15_gram824_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_15_gram826_run0 := by decide +kernel

private theorem box27686_15_gram826_run : box27686_15_gram824_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_15_gram826_run0 :=
  box27686_15_gram826_run0_eq

private def box27686_15_gram826_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram826_run0 0 0 1 10 (79518198899637) false).map Grid.toRows)
private def box27686_15_gram826_left : Option (Grid 12) := box27686_15_gram826_leftRows.map Grid.ofRows
private theorem box27686_15_gram826_left_eq : splitChild? row27686Orientation.signs box27686_15_gram826_run0 0 0 1 10 (79518198899637) false = box27686_15_gram826_left := by decide +kernel

private def box27686_15_gram826_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram826_run0 0 0 1 10 (79518198899637) true).map Grid.toRows)
private def box27686_15_gram826_right : Option (Grid 12) := box27686_15_gram826_rightRows.map Grid.ofRows
private theorem box27686_15_gram826_right_eq : splitChild? row27686Orientation.signs box27686_15_gram826_run0 0 0 1 10 (79518198899637) true = box27686_15_gram826_right := by decide +kernel

private def box27686_15_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram826_left.bind (run row27686Orientation.signs 14 0x765387a140515031632084a781735073607287a15471537175a1a471))).map Grid.toRows)
private def box27686_15_gram827_run0 : Option (Grid 12) := box27686_15_gram827_run0Rows.map Grid.ofRows
private theorem box27686_15_gram827_run0_eq : (box27686_15_gram826_left.bind (run row27686Orientation.signs 14 0x765387a140515031632084a781735073607287a15471537175a1a471)) = box27686_15_gram827_run0 := by decide +kernel

private theorem box27686_15_gram827_run : box27686_15_gram826_left.bind (run row27686Orientation.signs 14 0x765387a140515031632084a781735073607287a15471537175a1a471) = box27686_15_gram827_run0 :=
  box27686_15_gram827_run0_eq

private def box27686_15_gram827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram827_run0 0 0 3 7 (93202550291247) false).map Grid.toRows)
private def box27686_15_gram827_left : Option (Grid 12) := box27686_15_gram827_leftRows.map Grid.ofRows
private theorem box27686_15_gram827_left_eq : splitChild? row27686Orientation.signs box27686_15_gram827_run0 0 0 3 7 (93202550291247) false = box27686_15_gram827_left := by decide +kernel

private def box27686_15_gram827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram827_run0 0 0 3 7 (93202550291247) true).map Grid.toRows)
private def box27686_15_gram827_right : Option (Grid 12) := box27686_15_gram827_rightRows.map Grid.ofRows
private theorem box27686_15_gram827_right_eq : splitChild? row27686Orientation.signs box27686_15_gram827_run0 0 0 3 7 (93202550291247) true = box27686_15_gram827_right := by decide +kernel

private def box27686_15_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram827_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375978376329671867195417621984096b863a8a68561758573917381738073a653635287a185a184a1867185717621984061a59783527381732173a6537653635287a184a1405184a0849032709830632052738173a073807350736072a371537170313270))).map Grid.toRows)
private def box27686_15_gram828_run0 : Option (Grid 12) := box27686_15_gram828_run0Rows.map Grid.ofRows
private theorem box27686_15_gram828_run0_eq : (box27686_15_gram827_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375978376329671867195417621984096b863a8a68561758573917381738073a653635287a185a184a1867185717621984061a59783527381732173a6537653635287a184a1405184a0849032709830632052738173a073807350736072a371537170313270)) = box27686_15_gram828_run0 := by decide +kernel

private def box27686_15_gram828_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram828_run0.bind (run row27686Orientation.signs 24 0x63b996b8b39898b696756375978376329671867195417621984096b863a8a68561758573917381738073a653635287a1))).map Grid.toRows)
private def box27686_15_gram828_run32 : Option (Grid 12) := box27686_15_gram828_run32Rows.map Grid.ofRows
private theorem box27686_15_gram828_run32_eq : (box27686_15_gram828_run0.bind (run row27686Orientation.signs 24 0x63b996b8b39898b696756375978376329671867195417621984096b863a8a68561758573917381738073a653635287a1)) = box27686_15_gram828_run32 := by decide +kernel

private theorem box27686_15_gram828_run : box27686_15_gram827_left.bind (run row27686Orientation.signs 56 0x63b996b8b39898b696756375978376329671867195417621984096b863a8a68561758573917381738073a653635287a185a184a1867185717621984061a59783527381732173a6537653635287a184a1405184a0849032709830632052738173a073807350736072a371537170313270) = box27686_15_gram828_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x63b996b8b39898b696756375978376329671867195417621984096b863a8a68561758573917381738073a653635287a185a184a1867185717621984061a59783527381732173a6537653635287a184a1405184a0849032709830632052738173a073807350736072a371537170313270 box27686_15_gram828_run0_eq (box27686_15_gram828_run32_eq)

def box27686_15_gram828 : Tree 12 := .close 56 0x63b996b8b39898b696756375978376329671867195417621984096b863a8a68561758573917381738073a653635287a185a184a1867185717621984061a59783527381732173a6537653635287a184a1405184a0849032709830632052738173a073807350736072a371537170313270
private theorem box27686_15_gram828_checked : box27686_15_gram828.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram827_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram828_run (by decide +kernel)

private def box27686_15_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram827_right.bind (run row27686Orientation.signs 31 0x63b996b8b39898b6967186716371762196b86175978387a18671762161757621983061a5817321738073a653765363523270632052736072a37170313270))).map Grid.toRows)
private def box27686_15_gram829_run0 : Option (Grid 12) := box27686_15_gram829_run0Rows.map Grid.ofRows
private theorem box27686_15_gram829_run0_eq : (box27686_15_gram827_right.bind (run row27686Orientation.signs 31 0x63b996b8b39898b6967186716371762196b86175978387a18671762161757621983061a5817321738073a653765363523270632052736072a37170313270)) = box27686_15_gram829_run0 := by decide +kernel

private theorem box27686_15_gram829_run : box27686_15_gram827_right.bind (run row27686Orientation.signs 31 0x63b996b8b39898b6967186716371762196b86175978387a18671762161757621983061a5817321738073a653765363523270632052736072a37170313270) = box27686_15_gram829_run0 :=
  box27686_15_gram829_run0_eq

def box27686_15_gram829 : Tree 12 := .close 31 0x63b996b8b39898b6967186716371762196b86175978387a18671762161757621983061a5817321738073a653765363523270632052736072a37170313270
private theorem box27686_15_gram829_checked : box27686_15_gram829.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram827_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram829_run (by decide +kernel)

def box27686_15_gram827 : Tree 12 := .split 14 0x765387a140515031632084a781735073607287a15471537175a1a471 3 7 (93202550291247) box27686_15_gram828 box27686_15_gram829
private theorem box27686_15_gram827_checked : box27686_15_gram827.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram826_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram827_run box27686_15_gram827_left_eq box27686_15_gram827_right_eq box27686_15_gram828_checked box27686_15_gram829_checked

private def box27686_15_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram826_right.bind (run row27686Orientation.signs 7 0x76536320607287a15471537175a1))).map Grid.toRows)
private def box27686_15_gram830_run0 : Option (Grid 12) := box27686_15_gram830_run0Rows.map Grid.ofRows
private theorem box27686_15_gram830_run0_eq : (box27686_15_gram826_right.bind (run row27686Orientation.signs 7 0x76536320607287a15471537175a1)) = box27686_15_gram830_run0 := by decide +kernel

private theorem box27686_15_gram830_run : box27686_15_gram826_right.bind (run row27686Orientation.signs 7 0x76536320607287a15471537175a1) = box27686_15_gram830_run0 :=
  box27686_15_gram830_run0_eq

private def box27686_15_gram830_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram830_run0 0 0 3 7 (93202550291247) false).map Grid.toRows)
private def box27686_15_gram830_left : Option (Grid 12) := box27686_15_gram830_leftRows.map Grid.ofRows
private theorem box27686_15_gram830_left_eq : splitChild? row27686Orientation.signs box27686_15_gram830_run0 0 0 3 7 (93202550291247) false = box27686_15_gram830_left := by decide +kernel

private def box27686_15_gram830_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram830_run0 0 0 3 7 (93202550291247) true).map Grid.toRows)
private def box27686_15_gram830_right : Option (Grid 12) := box27686_15_gram830_rightRows.map Grid.ofRows
private theorem box27686_15_gram830_right_eq : splitChild? row27686Orientation.signs box27686_15_gram830_run0 0 0 3 7 (93202550291247) true = box27686_15_gram830_right := by decide +kernel

private def box27686_15_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram830_left.bind (run row27686Orientation.signs 31 0x63b996b8b39898b69671867163717621983096b886756175978385738671762161a521738073a6537653635287a132706320527381736072a37153717031))).map Grid.toRows)
private def box27686_15_gram831_run0 : Option (Grid 12) := box27686_15_gram831_run0Rows.map Grid.ofRows
private theorem box27686_15_gram831_run0_eq : (box27686_15_gram830_left.bind (run row27686Orientation.signs 31 0x63b996b8b39898b69671867163717621983096b886756175978385738671762161a521738073a6537653635287a132706320527381736072a37153717031)) = box27686_15_gram831_run0 := by decide +kernel

private theorem box27686_15_gram831_run : box27686_15_gram830_left.bind (run row27686Orientation.signs 31 0x63b996b8b39898b69671867163717621983096b886756175978385738671762161a521738073a6537653635287a132706320527381736072a37153717031) = box27686_15_gram831_run0 :=
  box27686_15_gram831_run0_eq

def box27686_15_gram831 : Tree 12 := .close 31 0x63b996b8b39898b69671867163717621983096b886756175978385738671762161a521738073a6537653635287a132706320527381736072a37153717031
private theorem box27686_15_gram831_checked : box27686_15_gram831.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram830_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram831_run (by decide +kernel)

private def box27686_15_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram830_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375867195417621983096b88675617597839173807387a186717621983061a597838573817321738073a6537653635287a13270983063205273817380736072a371537170313270))).map Grid.toRows)
private def box27686_15_gram832_run0 : Option (Grid 12) := box27686_15_gram832_run0Rows.map Grid.ofRows
private theorem box27686_15_gram832_run0_eq : (box27686_15_gram830_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375867195417621983096b88675617597839173807387a186717621983061a597838573817321738073a6537653635287a13270983063205273817380736072a371537170313270)) = box27686_15_gram832_run0 := by decide +kernel

private def box27686_15_gram832_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram832_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b696756375867195417621))).map Grid.toRows)
private def box27686_15_gram832_run32 : Option (Grid 12) := box27686_15_gram832_run32Rows.map Grid.ofRows
private theorem box27686_15_gram832_run32_eq : (box27686_15_gram832_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b696756375867195417621)) = box27686_15_gram832_run32 := by decide +kernel

private theorem box27686_15_gram832_run : box27686_15_gram830_right.bind (run row27686Orientation.signs 41 0x63b996b8b39898b696756375867195417621983096b88675617597839173807387a186717621983061a597838573817321738073a6537653635287a13270983063205273817380736072a371537170313270) = box27686_15_gram832_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x63b996b8b39898b696756375867195417621983096b88675617597839173807387a186717621983061a597838573817321738073a6537653635287a13270983063205273817380736072a371537170313270 box27686_15_gram832_run0_eq (box27686_15_gram832_run32_eq)

def box27686_15_gram832 : Tree 12 := .close 41 0x63b996b8b39898b696756375867195417621983096b88675617597839173807387a186717621983061a597838573817321738073a6537653635287a13270983063205273817380736072a371537170313270
private theorem box27686_15_gram832_checked : box27686_15_gram832.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram830_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram832_run (by decide +kernel)

def box27686_15_gram830 : Tree 12 := .split 7 0x76536320607287a15471537175a1 3 7 (93202550291247) box27686_15_gram831 box27686_15_gram832
private theorem box27686_15_gram830_checked : box27686_15_gram830.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram826_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram830_run box27686_15_gram830_left_eq box27686_15_gram830_right_eq box27686_15_gram831_checked box27686_15_gram832_checked

def box27686_15_gram826 : Tree 12 := .split 2 0x32707031 1 10 (79518198899637) box27686_15_gram827 box27686_15_gram830
private theorem box27686_15_gram826_checked : box27686_15_gram826.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram824_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram826_run box27686_15_gram826_left_eq box27686_15_gram826_right_eq box27686_15_gram827_checked box27686_15_gram830_checked

def box27686_15_gram824 : Tree 12 := .split 6 0x978392733270983080737031 1 7 (-33254500174424) box27686_15_gram825 box27686_15_gram826
theorem box27686_15_gram824_checked : box27686_15_gram824.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram823_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram824_run box27686_15_gram824_left_eq box27686_15_gram824_right_eq box27686_15_gram825_checked box27686_15_gram826_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
