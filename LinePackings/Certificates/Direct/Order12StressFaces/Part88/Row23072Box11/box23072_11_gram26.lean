module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box11.Bounds

/-! # Gram checks for row 23072 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23072_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram25_left.bind (run row23072Orientation.signs 27 0x64907120a16461b560526490213065103210705360527032867165b061b021307120321061b5738565b27032b251b051325021505310))).map Grid.toRows)
private def box23072_11_gram26_run0 : Option (Grid 12) := box23072_11_gram26_run0Rows.map Grid.ofRows
private theorem box23072_11_gram26_run0_eq : (box23072_11_gram25_left.bind (run row23072Orientation.signs 27 0x64907120a16461b560526490213065103210705360527032867165b061b021307120321061b5738565b27032b251b051325021505310)) = box23072_11_gram26_run0 := by decide +kernel

private theorem box23072_11_gram26_run : box23072_11_gram25_left.bind (run row23072Orientation.signs 27 0x64907120a16461b560526490213065103210705360527032867165b061b021307120321061b5738565b27032b251b051325021505310) = box23072_11_gram26_run0 :=
  box23072_11_gram26_run0_eq

private def box23072_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram26_run0 0 0 1 11 (103857954392575) false).map Grid.toRows)
private def box23072_11_gram26_left : Option (Grid 12) := box23072_11_gram26_leftRows.map Grid.ofRows
private theorem box23072_11_gram26_left_eq : splitChild? row23072Orientation.signs box23072_11_gram26_run0 0 0 1 11 (103857954392575) false = box23072_11_gram26_left := by decide +kernel

private def box23072_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram26_run0 0 0 1 11 (103857954392575) true).map Grid.toRows)
private def box23072_11_gram26_right : Option (Grid 12) := box23072_11_gram26_rightRows.map Grid.ofRows
private theorem box23072_11_gram26_right_eq : splitChild? row23072Orientation.signs box23072_11_gram26_run0 0 0 1 11 (103857954392575) true = box23072_11_gram26_right := by decide +kernel

private def box23072_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram26_left.bind (run row23072Orientation.signs 32 0x4196619491849164985385b184b164b1b48184ba81baa1b898b695b691b661b465846184a164a8b186b1b481b4906490b94084ba54b1b481406184ba81ba61a4a16484b1b4a18461b490649084baa1b8a164a8b1a861406161b0b96061b586b1b051))).map Grid.toRows)
private def box23072_11_gram27_run0 : Option (Grid 12) := box23072_11_gram27_run0Rows.map Grid.ofRows
private theorem box23072_11_gram27_run0_eq : (box23072_11_gram26_left.bind (run row23072Orientation.signs 32 0x4196619491849164985385b184b164b1b48184ba81baa1b898b695b691b661b465846184a164a8b186b1b481b4906490b94084ba54b1b481406184ba81ba61a4a16484b1b4a18461b490649084baa1b8a164a8b1a861406161b0b96061b586b1b051)) = box23072_11_gram27_run0 := by decide +kernel

private def box23072_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram27_run0.bind (run row23072Orientation.signs 17 0x4196619491849164985385b184b164b1b48184ba81baa1b898b695b691b661b46584))).map Grid.toRows)
private def box23072_11_gram27_run32 : Option (Grid 12) := box23072_11_gram27_run32Rows.map Grid.ofRows
private theorem box23072_11_gram27_run32_eq : (box23072_11_gram27_run0.bind (run row23072Orientation.signs 17 0x4196619491849164985385b184b164b1b48184ba81baa1b898b695b691b661b46584)) = box23072_11_gram27_run32 := by decide +kernel

private theorem box23072_11_gram27_run : box23072_11_gram26_left.bind (run row23072Orientation.signs 49 0x4196619491849164985385b184b164b1b48184ba81baa1b898b695b691b661b465846184a164a8b186b1b481b4906490b94084ba54b1b481406184ba81ba61a4a16484b1b4a18461b490649084baa1b8a164a8b1a861406161b0b96061b586b1b051) = box23072_11_gram27_run32 :=
  run_from_eq row23072Orientation.signs 32 17 0x4196619491849164985385b184b164b1b48184ba81baa1b898b695b691b661b465846184a164a8b186b1b481b4906490b94084ba54b1b481406184ba81ba61a4a16484b1b4a18461b490649084baa1b8a164a8b1a861406161b0b96061b586b1b051 box23072_11_gram27_run0_eq (box23072_11_gram27_run32_eq)

def box23072_11_gram27 : Tree 12 := .close 49 0x4196619491849164985385b184b164b1b48184ba81baa1b898b695b691b661b465846184a164a8b186b1b481b4906490b94084ba54b1b481406184ba81ba61a4a16484b1b4a18461b490649084baa1b8a164a8b1a861406161b0b96061b586b1b051
private theorem box23072_11_gram27_checked : box23072_11_gram27.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram26_left = true :=
  Tree.checkToFrom_close_eq box23072_11_gram27_run (by decide +kernel)

private def box23072_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram26_right.bind (run row23072Orientation.signs 27 0x74baa187a1647164a064b4906490a86174614061649074ba76a286b165b1406161b0b4906490b96061b5b7818671a2614061b05161b0))).map Grid.toRows)
private def box23072_11_gram28_run0 : Option (Grid 12) := box23072_11_gram28_run0Rows.map Grid.ofRows
private theorem box23072_11_gram28_run0_eq : (box23072_11_gram26_right.bind (run row23072Orientation.signs 27 0x74baa187a1647164a064b4906490a86174614061649074ba76a286b165b1406161b0b4906490b96061b5b7818671a2614061b05161b0)) = box23072_11_gram28_run0 := by decide +kernel

private theorem box23072_11_gram28_run : box23072_11_gram26_right.bind (run row23072Orientation.signs 27 0x74baa187a1647164a064b4906490a86174614061649074ba76a286b165b1406161b0b4906490b96061b5b7818671a2614061b05161b0) = box23072_11_gram28_run0 :=
  box23072_11_gram28_run0_eq

private def box23072_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram28_run0 0 0 0 5 (175995856655868) false).map Grid.toRows)
private def box23072_11_gram28_left : Option (Grid 12) := box23072_11_gram28_leftRows.map Grid.ofRows
private theorem box23072_11_gram28_left_eq : splitChild? row23072Orientation.signs box23072_11_gram28_run0 0 0 0 5 (175995856655868) false = box23072_11_gram28_left := by decide +kernel

private def box23072_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_11_gram28_run0 0 0 0 5 (175995856655868) true).map Grid.toRows)
private def box23072_11_gram28_right : Option (Grid 12) := box23072_11_gram28_rightRows.map Grid.ofRows
private theorem box23072_11_gram28_right_eq : splitChild? row23072Orientation.signs box23072_11_gram28_run0 0 0 0 5 (175995856655868) true = box23072_11_gram28_right := by decide +kernel

private def box23072_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram28_left.bind (run row23072Orientation.signs 26 0xa064a672a072a2b176a1a2714061b25161b021307120321071baa287a18782536052b7327132b761b351b251b051325021505310))).map Grid.toRows)
private def box23072_11_gram29_run0 : Option (Grid 12) := box23072_11_gram29_run0Rows.map Grid.ofRows
private theorem box23072_11_gram29_run0_eq : (box23072_11_gram28_left.bind (run row23072Orientation.signs 26 0xa064a672a072a2b176a1a2714061b25161b021307120321071baa287a18782536052b7327132b761b351b251b051325021505310)) = box23072_11_gram29_run0 := by decide +kernel

private theorem box23072_11_gram29_run : box23072_11_gram28_left.bind (run row23072Orientation.signs 26 0xa064a672a072a2b176a1a2714061b25161b021307120321071baa287a18782536052b7327132b761b351b251b051325021505310) = box23072_11_gram29_run0 :=
  box23072_11_gram29_run0_eq

def box23072_11_gram29 : Tree 12 := .close 26 0xa064a672a072a2b176a1a2714061b25161b021307120321071baa287a18782536052b7327132b761b351b251b051325021505310
private theorem box23072_11_gram29_checked : box23072_11_gram29.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box23072_11_gram29_run (by decide +kernel)

private def box23072_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram28_right.bind (run row23072Orientation.signs 32 0xa532a5b1a271a35121307120321071ba21a7a287a187a375a1647164a253a5b1b7a176a1a8717461b751a351762161b0649021307120321074ba71baa1b8b7a882a7a587a287a187a164a25382536052a8b1a5b165b1b781a871a8614061a3b061b0b4906490b960213071203210a3b8a1877385716476a2a0726052a2b1a0b17461a261b351b251b05121505310))).map Grid.toRows)
private def box23072_11_gram30_run0 : Option (Grid 12) := box23072_11_gram30_run0Rows.map Grid.ofRows
private theorem box23072_11_gram30_run0_eq : (box23072_11_gram28_right.bind (run row23072Orientation.signs 32 0xa532a5b1a271a35121307120321071ba21a7a287a187a375a1647164a253a5b1b7a176a1a8717461b751a351762161b0649021307120321074ba71baa1b8b7a882a7a587a287a187a164a25382536052a8b1a5b165b1b781a871a8614061a3b061b0b4906490b960213071203210a3b8a1877385716476a2a0726052a2b1a0b17461a261b351b251b05121505310)) = box23072_11_gram30_run0 := by decide +kernel

private def box23072_11_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram30_run0.bind (run row23072Orientation.signs 32 0xa532a5b1a271a35121307120321071ba21a7a287a187a375a1647164a253a5b1b7a176a1a8717461b751a351762161b0649021307120321074ba71baa1b8b7a882a7a587a287a187a164a2538253))).map Grid.toRows)
private def box23072_11_gram30_run32 : Option (Grid 12) := box23072_11_gram30_run32Rows.map Grid.ofRows
private theorem box23072_11_gram30_run32_eq : (box23072_11_gram30_run0.bind (run row23072Orientation.signs 32 0xa532a5b1a271a35121307120321071ba21a7a287a187a375a1647164a253a5b1b7a176a1a8717461b751a351762161b0649021307120321074ba71baa1b8b7a882a7a587a287a187a164a2538253)) = box23072_11_gram30_run32 := by decide +kernel

private def box23072_11_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_11_gram30_run32.bind (run row23072Orientation.signs 7 0xa532a5b1a271a351213071203210))).map Grid.toRows)
private def box23072_11_gram30_run64 : Option (Grid 12) := box23072_11_gram30_run64Rows.map Grid.ofRows
private theorem box23072_11_gram30_run64_eq : (box23072_11_gram30_run32.bind (run row23072Orientation.signs 7 0xa532a5b1a271a351213071203210)) = box23072_11_gram30_run64 := by decide +kernel

private theorem box23072_11_gram30_run : box23072_11_gram28_right.bind (run row23072Orientation.signs 71 0xa532a5b1a271a35121307120321071ba21a7a287a187a375a1647164a253a5b1b7a176a1a8717461b751a351762161b0649021307120321074ba71baa1b8b7a882a7a587a287a187a164a25382536052a8b1a5b165b1b781a871a8614061a3b061b0b4906490b960213071203210a3b8a1877385716476a2a0726052a2b1a0b17461a261b351b251b05121505310) = box23072_11_gram30_run64 :=
  run_from_eq row23072Orientation.signs 32 39 0xa532a5b1a271a35121307120321071ba21a7a287a187a375a1647164a253a5b1b7a176a1a8717461b751a351762161b0649021307120321074ba71baa1b8b7a882a7a587a287a187a164a25382536052a8b1a5b165b1b781a871a8614061a3b061b0b4906490b960213071203210a3b8a1877385716476a2a0726052a2b1a0b17461a261b351b251b05121505310 box23072_11_gram30_run0_eq (run_from_eq row23072Orientation.signs 32 7 0xa532a5b1a271a35121307120321071ba21a7a287a187a375a1647164a253a5b1b7a176a1a8717461b751a351762161b0649021307120321074ba71baa1b8b7a882a7a587a287a187a164a2538253 box23072_11_gram30_run32_eq (box23072_11_gram30_run64_eq))

def box23072_11_gram30 : Tree 12 := .close 71 0xa532a5b1a271a35121307120321071ba21a7a287a187a375a1647164a253a5b1b7a176a1a8717461b751a351762161b0649021307120321074ba71baa1b8b7a882a7a587a287a187a164a25382536052a8b1a5b165b1b781a871a8614061a3b061b0b4906490b960213071203210a3b8a1877385716476a2a0726052a2b1a0b17461a261b351b251b05121505310
private theorem box23072_11_gram30_checked : box23072_11_gram30.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box23072_11_gram30_run (by decide +kernel)

def box23072_11_gram28 : Tree 12 := .split 27 0x74baa187a1647164a064b4906490a86174614061649074ba76a286b165b1406161b0b4906490b96061b5b7818671a2614061b05161b0 0 5 (175995856655868) box23072_11_gram29 box23072_11_gram30
private theorem box23072_11_gram28_checked : box23072_11_gram28.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram26_right = true :=
  Tree.checkToFrom_split_eq box23072_11_gram28_run box23072_11_gram28_left_eq box23072_11_gram28_right_eq box23072_11_gram29_checked box23072_11_gram30_checked

def box23072_11_gram26 : Tree 12 := .split 27 0x64907120a16461b560526490213065103210705360527032867165b061b021307120321061b5738565b27032b251b051325021505310 1 11 (103857954392575) box23072_11_gram27 box23072_11_gram28
theorem box23072_11_gram26_checked : box23072_11_gram26.checkToFrom row23072Orientation.signs (fun _ => false) box23072_11_gram25_left = true :=
  Tree.checkToFrom_split_eq box23072_11_gram26_run box23072_11_gram26_left_eq box23072_11_gram26_right_eq box23072_11_gram27_checked box23072_11_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
