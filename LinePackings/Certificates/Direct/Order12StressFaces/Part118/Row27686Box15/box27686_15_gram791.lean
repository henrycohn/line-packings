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
private def box27686_15_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram775_right.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box27686_15_gram791_run0 : Option (Grid 12) := box27686_15_gram791_run0Rows.map Grid.ofRows
private theorem box27686_15_gram791_run0_eq : (box27686_15_gram775_right.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_15_gram791_run0 := by decide +kernel

private theorem box27686_15_gram791_run : box27686_15_gram775_right.bind (run row27686Orientation.signs 1 0x54a1) = box27686_15_gram791_run0 :=
  box27686_15_gram791_run0_eq

private def box27686_15_gram791_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram791_run0 0 0 3 7 (75275052380290) false).map Grid.toRows)
private def box27686_15_gram791_left : Option (Grid 12) := box27686_15_gram791_leftRows.map Grid.ofRows
private theorem box27686_15_gram791_left_eq : splitChild? row27686Orientation.signs box27686_15_gram791_run0 0 0 3 7 (75275052380290) false = box27686_15_gram791_left := by decide +kernel

private def box27686_15_gram791_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram791_run0 0 0 3 7 (75275052380290) true).map Grid.toRows)
private def box27686_15_gram791_right : Option (Grid 12) := box27686_15_gram791_rightRows.map Grid.ofRows
private theorem box27686_15_gram791_right_eq : splitChild? row27686Orientation.signs box27686_15_gram791_run0 0 0 3 7 (75275052380290) true = box27686_15_gram791_right := by decide +kernel

private def box27686_15_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram791_left.bind (run row27686Orientation.signs 12 0x32102130321021732130321021732130321087a32173a371))).map Grid.toRows)
private def box27686_15_gram792_run0 : Option (Grid 12) := box27686_15_gram792_run0Rows.map Grid.ofRows
private theorem box27686_15_gram792_run0_eq : (box27686_15_gram791_left.bind (run row27686Orientation.signs 12 0x32102130321021732130321021732130321087a32173a371)) = box27686_15_gram792_run0 := by decide +kernel

private theorem box27686_15_gram792_run : box27686_15_gram791_left.bind (run row27686Orientation.signs 12 0x32102130321021732130321021732130321087a32173a371) = box27686_15_gram792_run0 :=
  box27686_15_gram792_run0_eq

private def box27686_15_gram792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram792_run0 0 0 1 7 (-33254500174424) false).map Grid.toRows)
private def box27686_15_gram792_left : Option (Grid 12) := box27686_15_gram792_leftRows.map Grid.ofRows
private theorem box27686_15_gram792_left_eq : splitChild? row27686Orientation.signs box27686_15_gram792_run0 0 0 1 7 (-33254500174424) false = box27686_15_gram792_left := by decide +kernel

private def box27686_15_gram792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram792_run0 0 0 1 7 (-33254500174424) true).map Grid.toRows)
private def box27686_15_gram792_right : Option (Grid 12) := box27686_15_gram792_rightRows.map Grid.ofRows
private theorem box27686_15_gram792_right_eq : splitChild? row27686Orientation.signs box27686_15_gram792_run0 0 0 1 7 (-33254500174424) true = box27686_15_gram792_right := by decide +kernel

private def box27686_15_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram792_left.bind (run row27686Orientation.signs 31 0x817387a18493817387a198408493403184a0984081732173807387a15371437140313270632084a743a78173a073a072607287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_15_gram793_run0 : Option (Grid 12) := box27686_15_gram793_run0Rows.map Grid.ofRows
private theorem box27686_15_gram793_run0_eq : (box27686_15_gram792_left.bind (run row27686Orientation.signs 31 0x817387a18493817387a198408493403184a0984081732173807387a15371437140313270632084a743a78173a073a072607287a175a1a471a37143717031)) = box27686_15_gram793_run0 := by decide +kernel

private theorem box27686_15_gram793_run : box27686_15_gram792_left.bind (run row27686Orientation.signs 31 0x817387a18493817387a198408493403184a0984081732173807387a15371437140313270632084a743a78173a073a072607287a175a1a471a37143717031) = box27686_15_gram793_run0 :=
  box27686_15_gram793_run0_eq

private def box27686_15_gram793_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram793_run0 0 0 1 10 (102650048262244) false).map Grid.toRows)
private def box27686_15_gram793_left : Option (Grid 12) := box27686_15_gram793_leftRows.map Grid.ofRows
private theorem box27686_15_gram793_left_eq : splitChild? row27686Orientation.signs box27686_15_gram793_run0 0 0 1 10 (102650048262244) false = box27686_15_gram793_left := by decide +kernel

private def box27686_15_gram793_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram793_run0 0 0 1 10 (102650048262244) true).map Grid.toRows)
private def box27686_15_gram793_right : Option (Grid 12) := box27686_15_gram793_rightRows.map Grid.ofRows
private theorem box27686_15_gram793_right_eq : splitChild? row27686Orientation.signs box27686_15_gram793_run0 0 0 1 10 (102650048262244) true = box27686_15_gram793_right := by decide +kernel

private def box27686_15_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram793_left.bind (run row27686Orientation.signs 32 0x8176617581939173763287a1768186b963b996b8b398917481939783917387a1967197318621984061a5917481939783827391738073a6537653635287a1847153419174819397835273917387a154715371984091749783817387a175a184a1a471a37184a0))).map Grid.toRows)
private def box27686_15_gram794_run0 : Option (Grid 12) := box27686_15_gram794_run0Rows.map Grid.ofRows
private theorem box27686_15_gram794_run0_eq : (box27686_15_gram793_left.bind (run row27686Orientation.signs 32 0x8176617581939173763287a1768186b963b996b8b398917481939783917387a1967197318621984061a5917481939783827391738073a6537653635287a1847153419174819397835273917387a154715371984091749783817387a175a184a1a471a37184a0)) = box27686_15_gram794_run0 := by decide +kernel

private def box27686_15_gram794_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram794_run0.bind (run row27686Orientation.signs 19 0x8176617581939173763287a1768186b963b996b8b398917481939783917387a1967197318621))).map Grid.toRows)
private def box27686_15_gram794_run32 : Option (Grid 12) := box27686_15_gram794_run32Rows.map Grid.ofRows
private theorem box27686_15_gram794_run32_eq : (box27686_15_gram794_run0.bind (run row27686Orientation.signs 19 0x8176617581939173763287a1768186b963b996b8b398917481939783917387a1967197318621)) = box27686_15_gram794_run32 := by decide +kernel

private theorem box27686_15_gram794_run : box27686_15_gram793_left.bind (run row27686Orientation.signs 51 0x8176617581939173763287a1768186b963b996b8b398917481939783917387a1967197318621984061a5917481939783827391738073a6537653635287a1847153419174819397835273917387a154715371984091749783817387a175a184a1a471a37184a0) = box27686_15_gram794_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x8176617581939173763287a1768186b963b996b8b398917481939783917387a1967197318621984061a5917481939783827391738073a6537653635287a1847153419174819397835273917387a154715371984091749783817387a175a184a1a471a37184a0 box27686_15_gram794_run0_eq (box27686_15_gram794_run32_eq)

def box27686_15_gram794 : Tree 12 := .close 51 0x8176617581939173763287a1768186b963b996b8b398917481939783917387a1967197318621984061a5917481939783827391738073a6537653635287a1847153419174819397835273917387a154715371984091749783817387a175a184a1a471a37184a0
private theorem box27686_15_gram794_checked : box27686_15_gram794.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram793_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram794_run (by decide +kernel)

private def box27686_15_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram793_right.bind (run row27686Orientation.signs 32 0x826186b996b898b66175967186717621984096b861a59783817380738471a6218621984061a5827387a18471a62161a5a62161a581738073a65376539143635287a184a15371a2735273817387a175a1a471a37184a0))).map Grid.toRows)
private def box27686_15_gram795_run0 : Option (Grid 12) := box27686_15_gram795_run0Rows.map Grid.ofRows
private theorem box27686_15_gram795_run0_eq : (box27686_15_gram793_right.bind (run row27686Orientation.signs 32 0x826186b996b898b66175967186717621984096b861a59783817380738471a6218621984061a5827387a18471a62161a5a62161a581738073a65376539143635287a184a15371a2735273817387a175a1a471a37184a0)) = box27686_15_gram795_run0 := by decide +kernel

private def box27686_15_gram795_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram795_run0.bind (run row27686Orientation.signs 11 0x826186b996b898b66175967186717621984096b861a5))).map Grid.toRows)
private def box27686_15_gram795_run32 : Option (Grid 12) := box27686_15_gram795_run32Rows.map Grid.ofRows
private theorem box27686_15_gram795_run32_eq : (box27686_15_gram795_run0.bind (run row27686Orientation.signs 11 0x826186b996b898b66175967186717621984096b861a5)) = box27686_15_gram795_run32 := by decide +kernel

private theorem box27686_15_gram795_run : box27686_15_gram793_right.bind (run row27686Orientation.signs 43 0x826186b996b898b66175967186717621984096b861a59783817380738471a6218621984061a5827387a18471a62161a5a62161a581738073a65376539143635287a184a15371a2735273817387a175a1a471a37184a0) = box27686_15_gram795_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x826186b996b898b66175967186717621984096b861a59783817380738471a6218621984061a5827387a18471a62161a5a62161a581738073a65376539143635287a184a15371a2735273817387a175a1a471a37184a0 box27686_15_gram795_run0_eq (box27686_15_gram795_run32_eq)

def box27686_15_gram795 : Tree 12 := .close 43 0x826186b996b898b66175967186717621984096b861a59783817380738471a6218621984061a5827387a18471a62161a5a62161a581738073a65376539143635287a184a15371a2735273817387a175a1a471a37184a0
private theorem box27686_15_gram795_checked : box27686_15_gram795.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram793_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram795_run (by decide +kernel)

def box27686_15_gram793 : Tree 12 := .split 31 0x817387a18493817387a198408493403184a0984081732173807387a15371437140313270632084a743a78173a073a072607287a175a1a471a37143717031 1 10 (102650048262244) box27686_15_gram794 box27686_15_gram795
private theorem box27686_15_gram793_checked : box27686_15_gram793.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram792_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram793_run box27686_15_gram793_left_eq box27686_15_gram793_right_eq box27686_15_gram794_checked box27686_15_gram795_checked

private def box27686_15_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram792_right.bind (run row27686Orientation.signs 32 0x84a78173807387a1817387a16175817387a17621213032106175817387a17621213032106175817387a176212130321061a58173765387a1a6212130321061a5a2738173a653635287a1954197312130321052738173914387a15371403121306320321043a781732173607287a175a1a4715471a37143717031))).map Grid.toRows)
private def box27686_15_gram796_run0 : Option (Grid 12) := box27686_15_gram796_run0Rows.map Grid.ofRows
private theorem box27686_15_gram796_run0_eq : (box27686_15_gram792_right.bind (run row27686Orientation.signs 32 0x84a78173807387a1817387a16175817387a17621213032106175817387a17621213032106175817387a176212130321061a58173765387a1a6212130321061a5a2738173a653635287a1954197312130321052738173914387a15371403121306320321043a781732173607287a175a1a4715471a37143717031)) = box27686_15_gram796_run0 := by decide +kernel

private def box27686_15_gram796_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram796_run0.bind (run row27686Orientation.signs 29 0x84a78173807387a1817387a16175817387a17621213032106175817387a17621213032106175817387a176212130321061a58173765387a1a621))).map Grid.toRows)
private def box27686_15_gram796_run32 : Option (Grid 12) := box27686_15_gram796_run32Rows.map Grid.ofRows
private theorem box27686_15_gram796_run32_eq : (box27686_15_gram796_run0.bind (run row27686Orientation.signs 29 0x84a78173807387a1817387a16175817387a17621213032106175817387a17621213032106175817387a176212130321061a58173765387a1a621)) = box27686_15_gram796_run32 := by decide +kernel

private theorem box27686_15_gram796_run : box27686_15_gram792_right.bind (run row27686Orientation.signs 61 0x84a78173807387a1817387a16175817387a17621213032106175817387a17621213032106175817387a176212130321061a58173765387a1a6212130321061a5a2738173a653635287a1954197312130321052738173914387a15371403121306320321043a781732173607287a175a1a4715471a37143717031) = box27686_15_gram796_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x84a78173807387a1817387a16175817387a17621213032106175817387a17621213032106175817387a176212130321061a58173765387a1a6212130321061a5a2738173a653635287a1954197312130321052738173914387a15371403121306320321043a781732173607287a175a1a4715471a37143717031 box27686_15_gram796_run0_eq (box27686_15_gram796_run32_eq)

private def box27686_15_gram796_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram796_run32 0 0 1 10 (102650048262244) false).map Grid.toRows)
private def box27686_15_gram796_left : Option (Grid 12) := box27686_15_gram796_leftRows.map Grid.ofRows
private theorem box27686_15_gram796_left_eq : splitChild? row27686Orientation.signs box27686_15_gram796_run32 0 0 1 10 (102650048262244) false = box27686_15_gram796_left := by decide +kernel

private def box27686_15_gram796_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram796_run32 0 0 1 10 (102650048262244) true).map Grid.toRows)
private def box27686_15_gram796_right : Option (Grid 12) := box27686_15_gram796_rightRows.map Grid.ofRows
private theorem box27686_15_gram796_right_eq : splitChild? row27686Orientation.signs box27686_15_gram796_run32 0 0 1 10 (102650048262244) true = box27686_15_gram796_right := by decide +kernel

private def box27686_15_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram796_left.bind (run row27686Orientation.signs 22 0x827676838673827387636372763287a176816371826163a8a685617585738273817387a175a1a6718671a371))).map Grid.toRows)
private def box27686_15_gram797_run0 : Option (Grid 12) := box27686_15_gram797_run0Rows.map Grid.ofRows
private theorem box27686_15_gram797_run0_eq : (box27686_15_gram796_left.bind (run row27686Orientation.signs 22 0x827676838673827387636372763287a176816371826163a8a685617585738273817387a175a1a6718671a371)) = box27686_15_gram797_run0 := by decide +kernel

private theorem box27686_15_gram797_run : box27686_15_gram796_left.bind (run row27686Orientation.signs 22 0x827676838673827387636372763287a176816371826163a8a685617585738273817387a175a1a6718671a371) = box27686_15_gram797_run0 :=
  box27686_15_gram797_run0_eq

def box27686_15_gram797 : Tree 12 := .close 22 0x827676838673827387636372763287a176816371826163a8a685617585738273817387a175a1a6718671a371
private theorem box27686_15_gram797_checked : box27686_15_gram797.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram796_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram797_run (by decide +kernel)

private def box27686_15_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram796_right.bind (run row27686Orientation.signs 32 0x96406430631060a996b863b843a798b6b3a6ba8664a561a56175a9749783a0739753a38260728732763287a1a6817681a67196718671647163715371826195414031984096b863a884a743a7a68561758573a273827381738073975387a185a175a154a1a6718671a471a3719840))).map Grid.toRows)
private def box27686_15_gram798_run0 : Option (Grid 12) := box27686_15_gram798_run0Rows.map Grid.ofRows
private theorem box27686_15_gram798_run0_eq : (box27686_15_gram796_right.bind (run row27686Orientation.signs 32 0x96406430631060a996b863b843a798b6b3a6ba8664a561a56175a9749783a0739753a38260728732763287a1a6817681a67196718671647163715371826195414031984096b863a884a743a7a68561758573a273827381738073975387a185a175a154a1a6718671a471a3719840)) = box27686_15_gram798_run0 := by decide +kernel

private def box27686_15_gram798_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram798_run0.bind (run row27686Orientation.signs 23 0x96406430631060a996b863b843a798b6b3a6ba8664a561a56175a9749783a0739753a38260728732763287a1a681))).map Grid.toRows)
private def box27686_15_gram798_run32 : Option (Grid 12) := box27686_15_gram798_run32Rows.map Grid.ofRows
private theorem box27686_15_gram798_run32_eq : (box27686_15_gram798_run0.bind (run row27686Orientation.signs 23 0x96406430631060a996b863b843a798b6b3a6ba8664a561a56175a9749783a0739753a38260728732763287a1a681)) = box27686_15_gram798_run32 := by decide +kernel

private theorem box27686_15_gram798_run : box27686_15_gram796_right.bind (run row27686Orientation.signs 55 0x96406430631060a996b863b843a798b6b3a6ba8664a561a56175a9749783a0739753a38260728732763287a1a6817681a67196718671647163715371826195414031984096b863a884a743a7a68561758573a273827381738073975387a185a175a154a1a6718671a471a3719840) = box27686_15_gram798_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x96406430631060a996b863b843a798b6b3a6ba8664a561a56175a9749783a0739753a38260728732763287a1a6817681a67196718671647163715371826195414031984096b863a884a743a7a68561758573a273827381738073975387a185a175a154a1a6718671a471a3719840 box27686_15_gram798_run0_eq (box27686_15_gram798_run32_eq)

def box27686_15_gram798 : Tree 12 := .close 55 0x96406430631060a996b863b843a798b6b3a6ba8664a561a56175a9749783a0739753a38260728732763287a1a6817681a67196718671647163715371826195414031984096b863a884a743a7a68561758573a273827381738073975387a185a175a154a1a6718671a471a3719840
private theorem box27686_15_gram798_checked : box27686_15_gram798.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram796_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram798_run (by decide +kernel)

def box27686_15_gram796 : Tree 12 := .split 61 0x84a78173807387a1817387a16175817387a17621213032106175817387a17621213032106175817387a176212130321061a58173765387a1a6212130321061a5a2738173a653635287a1954197312130321052738173914387a15371403121306320321043a781732173607287a175a1a4715471a37143717031 1 10 (102650048262244) box27686_15_gram797 box27686_15_gram798
private theorem box27686_15_gram796_checked : box27686_15_gram796.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram792_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram796_run box27686_15_gram796_left_eq box27686_15_gram796_right_eq box27686_15_gram797_checked box27686_15_gram798_checked

def box27686_15_gram792 : Tree 12 := .split 12 0x32102130321021732130321021732130321087a32173a371 1 7 (-33254500174424) box27686_15_gram793 box27686_15_gram796
private theorem box27686_15_gram792_checked : box27686_15_gram792.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram791_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram792_run box27686_15_gram792_left_eq box27686_15_gram792_right_eq box27686_15_gram793_checked box27686_15_gram796_checked

private def box27686_15_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram791_right.bind (run row27686Orientation.signs 5 0x9230327087a3a3717031))).map Grid.toRows)
private def box27686_15_gram799_run0 : Option (Grid 12) := box27686_15_gram799_run0Rows.map Grid.ofRows
private theorem box27686_15_gram799_run0_eq : (box27686_15_gram791_right.bind (run row27686Orientation.signs 5 0x9230327087a3a3717031)) = box27686_15_gram799_run0 := by decide +kernel

private theorem box27686_15_gram799_run : box27686_15_gram791_right.bind (run row27686Orientation.signs 5 0x9230327087a3a3717031) = box27686_15_gram799_run0 :=
  box27686_15_gram799_run0_eq

private def box27686_15_gram799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram799_run0 0 0 1 7 (-33254500174424) false).map Grid.toRows)
private def box27686_15_gram799_left : Option (Grid 12) := box27686_15_gram799_leftRows.map Grid.ofRows
private theorem box27686_15_gram799_left_eq : splitChild? row27686Orientation.signs box27686_15_gram799_run0 0 0 1 7 (-33254500174424) false = box27686_15_gram799_left := by decide +kernel

private def box27686_15_gram799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram799_run0 0 0 1 7 (-33254500174424) true).map Grid.toRows)
private def box27686_15_gram799_right : Option (Grid 12) := box27686_15_gram799_rightRows.map Grid.ofRows
private theorem box27686_15_gram799_right_eq : splitChild? row27686Orientation.signs box27686_15_gram799_run0 0 0 1 7 (-33254500174424) true = box27686_15_gram799_right := by decide +kernel

private def box27686_15_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram799_left.bind (run row27686Orientation.signs 20 0x849381939840403184a09143437140313270632084a743a7a0738073a072607287a1a471a3717031))).map Grid.toRows)
private def box27686_15_gram800_run0 : Option (Grid 12) := box27686_15_gram800_run0Rows.map Grid.ofRows
private theorem box27686_15_gram800_run0_eq : (box27686_15_gram799_left.bind (run row27686Orientation.signs 20 0x849381939840403184a09143437140313270632084a743a7a0738073a072607287a1a471a3717031)) = box27686_15_gram800_run0 := by decide +kernel

private theorem box27686_15_gram800_run : box27686_15_gram799_left.bind (run row27686Orientation.signs 20 0x849381939840403184a09143437140313270632084a743a7a0738073a072607287a1a471a3717031) = box27686_15_gram800_run0 :=
  box27686_15_gram800_run0_eq

private def box27686_15_gram800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram800_run0 0 0 1 10 (102650048262244) false).map Grid.toRows)
private def box27686_15_gram800_left : Option (Grid 12) := box27686_15_gram800_leftRows.map Grid.ofRows
private theorem box27686_15_gram800_left_eq : splitChild? row27686Orientation.signs box27686_15_gram800_run0 0 0 1 10 (102650048262244) false = box27686_15_gram800_left := by decide +kernel

private def box27686_15_gram800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram800_run0 0 0 1 10 (102650048262244) true).map Grid.toRows)
private def box27686_15_gram800_right : Option (Grid 12) := box27686_15_gram800_rightRows.map Grid.ofRows
private theorem box27686_15_gram800_right_eq : splitChild? row27686Orientation.signs box27686_15_gram800_run0 0 0 1 10 (102650048262244) true = box27686_15_gram800_right := by decide +kernel

private def box27686_15_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram800_left.bind (run row27686Orientation.signs 32 0x64a06490a68096806480861086b961a960a996b896a586a564a561a5a685a97497838073a6538653635287a1a081957185719541854197318490984052b6819391738471903184909840b597b297917497838173807387a1b78195719541903192a0b198b197b184a97481939173b78184719731903184909840b1849174b7939783b1835273807387a184715341903184909840b3988193917384715471537198409174a9839783a273a073807387a175a184a1a471a371))).map Grid.toRows)
private def box27686_15_gram801_run0 : Option (Grid 12) := box27686_15_gram801_run0Rows.map Grid.ofRows
private theorem box27686_15_gram801_run0_eq : (box27686_15_gram800_left.bind (run row27686Orientation.signs 32 0x64a06490a68096806480861086b961a960a996b896a586a564a561a5a685a97497838073a6538653635287a1a081957185719541854197318490984052b6819391738471903184909840b597b297917497838173807387a1b78195719541903192a0b198b197b184a97481939173b78184719731903184909840b1849174b7939783b1835273807387a184715341903184909840b3988193917384715471537198409174a9839783a273a073807387a175a184a1a471a371)) = box27686_15_gram801_run0 := by decide +kernel

private def box27686_15_gram801_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram801_run0.bind (run row27686Orientation.signs 32 0x64a06490a68096806480861086b961a960a996b896a586a564a561a5a685a97497838073a6538653635287a1a081957185719541854197318490984052b6819391738471903184909840b597b297917497838173807387a1b78195719541903192a0b198b197b184a97481939173b7818471973190318490))).map Grid.toRows)
private def box27686_15_gram801_run32 : Option (Grid 12) := box27686_15_gram801_run32Rows.map Grid.ofRows
private theorem box27686_15_gram801_run32_eq : (box27686_15_gram801_run0.bind (run row27686Orientation.signs 32 0x64a06490a68096806480861086b961a960a996b896a586a564a561a5a685a97497838073a6538653635287a1a081957185719541854197318490984052b6819391738471903184909840b597b297917497838173807387a1b78195719541903192a0b198b197b184a97481939173b7818471973190318490)) = box27686_15_gram801_run32 := by decide +kernel

private def box27686_15_gram801_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram801_run32.bind (run row27686Orientation.signs 28 0x64a06490a68096806480861086b961a960a996b896a586a564a561a5a685a97497838073a6538653635287a1a08195718571954185419731))).map Grid.toRows)
private def box27686_15_gram801_run64 : Option (Grid 12) := box27686_15_gram801_run64Rows.map Grid.ofRows
private theorem box27686_15_gram801_run64_eq : (box27686_15_gram801_run32.bind (run row27686Orientation.signs 28 0x64a06490a68096806480861086b961a960a996b896a586a564a561a5a685a97497838073a6538653635287a1a08195718571954185419731)) = box27686_15_gram801_run64 := by decide +kernel

private theorem box27686_15_gram801_run : box27686_15_gram800_left.bind (run row27686Orientation.signs 92 0x64a06490a68096806480861086b961a960a996b896a586a564a561a5a685a97497838073a6538653635287a1a081957185719541854197318490984052b6819391738471903184909840b597b297917497838173807387a1b78195719541903192a0b198b197b184a97481939173b78184719731903184909840b1849174b7939783b1835273807387a184715341903184909840b3988193917384715471537198409174a9839783a273a073807387a175a184a1a471a371) = box27686_15_gram801_run64 :=
  run_from_eq row27686Orientation.signs 32 60 0x64a06490a68096806480861086b961a960a996b896a586a564a561a5a685a97497838073a6538653635287a1a081957185719541854197318490984052b6819391738471903184909840b597b297917497838173807387a1b78195719541903192a0b198b197b184a97481939173b78184719731903184909840b1849174b7939783b1835273807387a184715341903184909840b3988193917384715471537198409174a9839783a273a073807387a175a184a1a471a371 box27686_15_gram801_run0_eq (run_from_eq row27686Orientation.signs 32 28 0x64a06490a68096806480861086b961a960a996b896a586a564a561a5a685a97497838073a6538653635287a1a081957185719541854197318490984052b6819391738471903184909840b597b297917497838173807387a1b78195719541903192a0b198b197b184a97481939173b7818471973190318490 box27686_15_gram801_run32_eq (box27686_15_gram801_run64_eq))

def box27686_15_gram801 : Tree 12 := .close 92 0x64a06490a68096806480861086b961a960a996b896a586a564a561a5a685a97497838073a6538653635287a1a081957185719541854197318490984052b6819391738471903184909840b597b297917497838173807387a1b78195719541903192a0b198b197b184a97481939173b78184719731903184909840b1849174b7939783b1835273807387a184715341903184909840b3988193917384715471537198409174a9839783a273a073807387a175a184a1a471a371
private theorem box27686_15_gram801_checked : box27686_15_gram801.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram800_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram801_run (by decide +kernel)

private def box27686_15_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram800_right.bind (run row27686Orientation.signs 6 0x847187a175a184a154a1a471))).map Grid.toRows)
private def box27686_15_gram802_run0 : Option (Grid 12) := box27686_15_gram802_run0Rows.map Grid.ofRows
private theorem box27686_15_gram802_run0_eq : (box27686_15_gram800_right.bind (run row27686Orientation.signs 6 0x847187a175a184a154a1a471)) = box27686_15_gram802_run0 := by decide +kernel

private theorem box27686_15_gram802_run : box27686_15_gram800_right.bind (run row27686Orientation.signs 6 0x847187a175a184a154a1a471) = box27686_15_gram802_run0 :=
  box27686_15_gram802_run0_eq

private def box27686_15_gram802_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram802_run0 0 0 3 7 (81250885017276) false).map Grid.toRows)
private def box27686_15_gram802_left : Option (Grid 12) := box27686_15_gram802_leftRows.map Grid.ofRows
private theorem box27686_15_gram802_left_eq : splitChild? row27686Orientation.signs box27686_15_gram802_run0 0 0 3 7 (81250885017276) false = box27686_15_gram802_left := by decide +kernel

private def box27686_15_gram802_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram802_run0 0 0 3 7 (81250885017276) true).map Grid.toRows)
private def box27686_15_gram802_right : Option (Grid 12) := box27686_15_gram802_rightRows.map Grid.ofRows
private theorem box27686_15_gram802_right_eq : splitChild? row27686Orientation.signs box27686_15_gram802_run0 0 0 3 7 (81250885017276) true = box27686_15_gram802_right := by decide +kernel

private def box27686_15_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram802_left.bind (run row27686Orientation.signs 32 0x409898b69675867597838573807387a19671957184719541762196b886a561a58193978385732173a65376539143635287a132709840632043a78193527380739143a371537143717031))).map Grid.toRows)
private def box27686_15_gram803_run0 : Option (Grid 12) := box27686_15_gram803_run0Rows.map Grid.ofRows
private theorem box27686_15_gram803_run0_eq : (box27686_15_gram802_left.bind (run row27686Orientation.signs 32 0x409898b69675867597838573807387a19671957184719541762196b886a561a58193978385732173a65376539143635287a132709840632043a78193527380739143a371537143717031)) = box27686_15_gram803_run0 := by decide +kernel

private def box27686_15_gram803_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram803_run0.bind (run row27686Orientation.signs 5 0x409898b6967586759783))).map Grid.toRows)
private def box27686_15_gram803_run32 : Option (Grid 12) := box27686_15_gram803_run32Rows.map Grid.ofRows
private theorem box27686_15_gram803_run32_eq : (box27686_15_gram803_run0.bind (run row27686Orientation.signs 5 0x409898b6967586759783)) = box27686_15_gram803_run32 := by decide +kernel

private theorem box27686_15_gram803_run : box27686_15_gram802_left.bind (run row27686Orientation.signs 37 0x409898b69675867597838573807387a19671957184719541762196b886a561a58193978385732173a65376539143635287a132709840632043a78193527380739143a371537143717031) = box27686_15_gram803_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x409898b69675867597838573807387a19671957184719541762196b886a561a58193978385732173a65376539143635287a132709840632043a78193527380739143a371537143717031 box27686_15_gram803_run0_eq (box27686_15_gram803_run32_eq)

def box27686_15_gram803 : Tree 12 := .close 37 0x409898b69675867597838573807387a19671957184719541762196b886a561a58193978385732173a65376539143635287a132709840632043a78193527380739143a371537143717031
private theorem box27686_15_gram803_checked : box27686_15_gram803.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram802_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram803_run (by decide +kernel)

private def box27686_15_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram802_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563759783857387a196718671957195417621984061a58193978321738073a65391437692635292a03270a9409840632043a7a9839783a2735273a073a37153717031))).map Grid.toRows)
private def box27686_15_gram804_run0 : Option (Grid 12) := box27686_15_gram804_run0Rows.map Grid.ofRows
private theorem box27686_15_gram804_run0_eq : (box27686_15_gram802_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563759783857387a196718671957195417621984061a58193978321738073a65391437692635292a03270a9409840632043a7a9839783a2735273a073a37153717031)) = box27686_15_gram804_run0 := by decide +kernel

private def box27686_15_gram804_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram804_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967586756375))).map Grid.toRows)
private def box27686_15_gram804_run32 : Option (Grid 12) := box27686_15_gram804_run32Rows.map Grid.ofRows
private theorem box27686_15_gram804_run32_eq : (box27686_15_gram804_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967586756375)) = box27686_15_gram804_run32 := by decide +kernel

private theorem box27686_15_gram804_run : box27686_15_gram802_right.bind (run row27686Orientation.signs 39 0x63b996b8b39898b69675867563759783857387a196718671957195417621984061a58193978321738073a65391437692635292a03270a9409840632043a7a9839783a2735273a073a37153717031) = box27686_15_gram804_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63b996b8b39898b69675867563759783857387a196718671957195417621984061a58193978321738073a65391437692635292a03270a9409840632043a7a9839783a2735273a073a37153717031 box27686_15_gram804_run0_eq (box27686_15_gram804_run32_eq)

def box27686_15_gram804 : Tree 12 := .close 39 0x63b996b8b39898b69675867563759783857387a196718671957195417621984061a58193978321738073a65391437692635292a03270a9409840632043a7a9839783a2735273a073a37153717031
private theorem box27686_15_gram804_checked : box27686_15_gram804.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram802_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram804_run (by decide +kernel)

def box27686_15_gram802 : Tree 12 := .split 6 0x847187a175a184a154a1a471 3 7 (81250885017276) box27686_15_gram803 box27686_15_gram804
private theorem box27686_15_gram802_checked : box27686_15_gram802.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram800_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram802_run box27686_15_gram802_left_eq box27686_15_gram802_right_eq box27686_15_gram803_checked box27686_15_gram804_checked

def box27686_15_gram800 : Tree 12 := .split 20 0x849381939840403184a09143437140313270632084a743a7a0738073a072607287a1a471a3717031 1 10 (102650048262244) box27686_15_gram801 box27686_15_gram802
private theorem box27686_15_gram800_checked : box27686_15_gram800.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram799_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram800_run box27686_15_gram800_left_eq box27686_15_gram800_right_eq box27686_15_gram801_checked box27686_15_gram802_checked

private def box27686_15_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram799_right.bind (run row27686Orientation.signs 6 0x3270817387a1547176517031))).map Grid.toRows)
private def box27686_15_gram805_run0 : Option (Grid 12) := box27686_15_gram805_run0Rows.map Grid.ofRows
private theorem box27686_15_gram805_run0_eq : (box27686_15_gram799_right.bind (run row27686Orientation.signs 6 0x3270817387a1547176517031)) = box27686_15_gram805_run0 := by decide +kernel

private theorem box27686_15_gram805_run : box27686_15_gram799_right.bind (run row27686Orientation.signs 6 0x3270817387a1547176517031) = box27686_15_gram805_run0 :=
  box27686_15_gram805_run0_eq

private def box27686_15_gram805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram805_run0 0 0 1 10 (102650048262244) false).map Grid.toRows)
private def box27686_15_gram805_left : Option (Grid 12) := box27686_15_gram805_leftRows.map Grid.ofRows
private theorem box27686_15_gram805_left_eq : splitChild? row27686Orientation.signs box27686_15_gram805_run0 0 0 1 10 (102650048262244) false = box27686_15_gram805_left := by decide +kernel

private def box27686_15_gram805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram805_run0 0 0 1 10 (102650048262244) true).map Grid.toRows)
private def box27686_15_gram805_right : Option (Grid 12) := box27686_15_gram805_rightRows.map Grid.ofRows
private theorem box27686_15_gram805_right_eq : splitChild? row27686Orientation.signs box27686_15_gram805_run0 0 0 1 10 (102650048262244) true = box27686_15_gram805_right := by decide +kernel

private def box27686_15_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram805_left.bind (run row27686Orientation.signs 17 0x87a184a1405184a752738173507387a15471537163208173607287a175a154a1a471))).map Grid.toRows)
private def box27686_15_gram806_run0 : Option (Grid 12) := box27686_15_gram806_run0Rows.map Grid.ofRows
private theorem box27686_15_gram806_run0_eq : (box27686_15_gram805_left.bind (run row27686Orientation.signs 17 0x87a184a1405184a752738173507387a15471537163208173607287a175a154a1a471)) = box27686_15_gram806_run0 := by decide +kernel

private theorem box27686_15_gram806_run : box27686_15_gram805_left.bind (run row27686Orientation.signs 17 0x87a184a1405184a752738173507387a15471537163208173607287a175a154a1a471) = box27686_15_gram806_run0 :=
  box27686_15_gram806_run0_eq

private def box27686_15_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram806_run0 0 0 3 7 (81250885017276) false).map Grid.toRows)
private def box27686_15_gram806_left : Option (Grid 12) := box27686_15_gram806_leftRows.map Grid.ofRows
private theorem box27686_15_gram806_left_eq : splitChild? row27686Orientation.signs box27686_15_gram806_run0 0 0 3 7 (81250885017276) false = box27686_15_gram806_left := by decide +kernel

private def box27686_15_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram806_run0 0 0 3 7 (81250885017276) true).map Grid.toRows)
private def box27686_15_gram806_right : Option (Grid 12) := box27686_15_gram806_rightRows.map Grid.ofRows
private theorem box27686_15_gram806_right_eq : splitChild? row27686Orientation.signs box27686_15_gram806_run0 0 0 3 7 (81250885017276) true = box27686_15_gram806_right := by decide +kernel

private def box27686_15_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram806_left.bind (run row27686Orientation.signs 32 0x60a996b898b696756072a6817681967186719541762196b8a68586756175a9749783857381732173914387a18671762198402130321043a761a581732173a0738073a65376536352a371537170313270))).map Grid.toRows)
private def box27686_15_gram807_run0 : Option (Grid 12) := box27686_15_gram807_run0Rows.map Grid.ofRows
private theorem box27686_15_gram807_run0_eq : (box27686_15_gram806_left.bind (run row27686Orientation.signs 32 0x60a996b898b696756072a6817681967186719541762196b8a68586756175a9749783857381732173914387a18671762198402130321043a761a581732173a0738073a65376536352a371537170313270)) = box27686_15_gram807_run0 := by decide +kernel

private def box27686_15_gram807_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram807_run0.bind (run row27686Orientation.signs 8 0x60a996b898b696756072a68176819671))).map Grid.toRows)
private def box27686_15_gram807_run32 : Option (Grid 12) := box27686_15_gram807_run32Rows.map Grid.ofRows
private theorem box27686_15_gram807_run32_eq : (box27686_15_gram807_run0.bind (run row27686Orientation.signs 8 0x60a996b898b696756072a68176819671)) = box27686_15_gram807_run32 := by decide +kernel

private theorem box27686_15_gram807_run : box27686_15_gram806_left.bind (run row27686Orientation.signs 40 0x60a996b898b696756072a6817681967186719541762196b8a68586756175a9749783857381732173914387a18671762198402130321043a761a581732173a0738073a65376536352a371537170313270) = box27686_15_gram807_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x60a996b898b696756072a6817681967186719541762196b8a68586756175a9749783857381732173914387a18671762198402130321043a761a581732173a0738073a65376536352a371537170313270 box27686_15_gram807_run0_eq (box27686_15_gram807_run32_eq)

def box27686_15_gram807 : Tree 12 := .close 40 0x60a996b898b696756072a6817681967186719541762196b8a68586756175a9749783857381732173914387a18671762198402130321043a761a581732173a0738073a65376536352a371537170313270
private theorem box27686_15_gram807_checked : box27686_15_gram807.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram806_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram807_run (by decide +kernel)

private def box27686_15_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram806_right.bind (run row27686Orientation.signs 32 0x96b898b69675978376819671867195417621984096b88675617581732173914387a184a18671405176213270984043a761a5978385738173217380735073a65376536352a37170313270))).map Grid.toRows)
private def box27686_15_gram808_run0 : Option (Grid 12) := box27686_15_gram808_run0Rows.map Grid.ofRows
private theorem box27686_15_gram808_run0_eq : (box27686_15_gram806_right.bind (run row27686Orientation.signs 32 0x96b898b69675978376819671867195417621984096b88675617581732173914387a184a18671405176213270984043a761a5978385738173217380735073a65376536352a37170313270)) = box27686_15_gram808_run0 := by decide +kernel

private def box27686_15_gram808_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram808_run0.bind (run row27686Orientation.signs 5 0x96b898b6967597837681))).map Grid.toRows)
private def box27686_15_gram808_run32 : Option (Grid 12) := box27686_15_gram808_run32Rows.map Grid.ofRows
private theorem box27686_15_gram808_run32_eq : (box27686_15_gram808_run0.bind (run row27686Orientation.signs 5 0x96b898b6967597837681)) = box27686_15_gram808_run32 := by decide +kernel

private theorem box27686_15_gram808_run : box27686_15_gram806_right.bind (run row27686Orientation.signs 37 0x96b898b69675978376819671867195417621984096b88675617581732173914387a184a18671405176213270984043a761a5978385738173217380735073a65376536352a37170313270) = box27686_15_gram808_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x96b898b69675978376819671867195417621984096b88675617581732173914387a184a18671405176213270984043a761a5978385738173217380735073a65376536352a37170313270 box27686_15_gram808_run0_eq (box27686_15_gram808_run32_eq)

def box27686_15_gram808 : Tree 12 := .close 37 0x96b898b69675978376819671867195417621984096b88675617581732173914387a184a18671405176213270984043a761a5978385738173217380735073a65376536352a37170313270
private theorem box27686_15_gram808_checked : box27686_15_gram808.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram806_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram808_run (by decide +kernel)

def box27686_15_gram806 : Tree 12 := .split 17 0x87a184a1405184a752738173507387a15471537163208173607287a175a154a1a471 3 7 (81250885017276) box27686_15_gram807 box27686_15_gram808
private theorem box27686_15_gram806_checked : box27686_15_gram806.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram805_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram806_run box27686_15_gram806_left_eq box27686_15_gram806_right_eq box27686_15_gram807_checked box27686_15_gram808_checked

private def box27686_15_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram805_right.bind (run row27686Orientation.signs 18 0x817387a184a75273817387a153714031632043a7a2738173607287a175a154a1a471a371))).map Grid.toRows)
private def box27686_15_gram809_run0 : Option (Grid 12) := box27686_15_gram809_run0Rows.map Grid.ofRows
private theorem box27686_15_gram809_run0_eq : (box27686_15_gram805_right.bind (run row27686Orientation.signs 18 0x817387a184a75273817387a153714031632043a7a2738173607287a175a154a1a471a371)) = box27686_15_gram809_run0 := by decide +kernel

private theorem box27686_15_gram809_run : box27686_15_gram805_right.bind (run row27686Orientation.signs 18 0x817387a184a75273817387a153714031632043a7a2738173607287a175a154a1a471a371) = box27686_15_gram809_run0 :=
  box27686_15_gram809_run0_eq

private def box27686_15_gram809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram809_run0 0 0 3 7 (81250885017276) false).map Grid.toRows)
private def box27686_15_gram809_left : Option (Grid 12) := box27686_15_gram809_leftRows.map Grid.ofRows
private theorem box27686_15_gram809_left_eq : splitChild? row27686Orientation.signs box27686_15_gram809_run0 0 0 3 7 (81250885017276) false = box27686_15_gram809_left := by decide +kernel

private def box27686_15_gram809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram809_run0 0 0 3 7 (81250885017276) true).map Grid.toRows)
private def box27686_15_gram809_right : Option (Grid 12) := box27686_15_gram809_rightRows.map Grid.ofRows
private theorem box27686_15_gram809_right_eq : splitChild? row27686Orientation.signs box27686_15_gram809_run0 0 0 3 7 (81250885017276) true = box27686_15_gram809_right := by decide +kernel

private def box27686_15_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram809_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6967563759783975387a176819671867195417621984096b88675617597838573817321738073914387a184a1854140318621762132a0984043a761a5a273827381732173a0738073a6537653a072635287a184a18471a371537170313270))).map Grid.toRows)
private def box27686_15_gram810_run0 : Option (Grid 12) := box27686_15_gram810_run0Rows.map Grid.ofRows
private theorem box27686_15_gram810_run0_eq : (box27686_15_gram809_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6967563759783975387a176819671867195417621984096b88675617597838573817321738073914387a184a1854140318621762132a0984043a761a5a273827381732173a0738073a6537653a072635287a184a18471a371537170313270)) = box27686_15_gram810_run0 := by decide +kernel

private def box27686_15_gram810_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram810_run0.bind (run row27686Orientation.signs 18 0x63b8b39898b6967563759783975387a176819671867195417621984096b8867561759783))).map Grid.toRows)
private def box27686_15_gram810_run32 : Option (Grid 12) := box27686_15_gram810_run32Rows.map Grid.ofRows
private theorem box27686_15_gram810_run32_eq : (box27686_15_gram810_run0.bind (run row27686Orientation.signs 18 0x63b8b39898b6967563759783975387a176819671867195417621984096b8867561759783)) = box27686_15_gram810_run32 := by decide +kernel

private theorem box27686_15_gram810_run : box27686_15_gram809_left.bind (run row27686Orientation.signs 50 0x63b8b39898b6967563759783975387a176819671867195417621984096b88675617597838573817321738073914387a184a1854140318621762132a0984043a761a5a273827381732173a0738073a6537653a072635287a184a18471a371537170313270) = box27686_15_gram810_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x63b8b39898b6967563759783975387a176819671867195417621984096b88675617597838573817321738073914387a184a1854140318621762132a0984043a761a5a273827381732173a0738073a6537653a072635287a184a18471a371537170313270 box27686_15_gram810_run0_eq (box27686_15_gram810_run32_eq)

def box27686_15_gram810 : Tree 12 := .close 50 0x63b8b39898b6967563759783975387a176819671867195417621984096b88675617597838573817321738073914387a184a1854140318621762132a0984043a761a5a273827381732173a0738073a6537653a072635287a184a18471a371537170313270
private theorem box27686_15_gram810_checked : box27686_15_gram810.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram809_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram810_run (by decide +kernel)

private def box27686_15_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram809_right.bind (run row27686Orientation.signs 32 0x63b8b39898b696756375978386717621984096b88675617521738073975387a184a14051954185418621762132a0984061a58573a273827381732173a07380735073a65376539143a072635287a184a18471a371437170313270))).map Grid.toRows)
private def box27686_15_gram811_run0 : Option (Grid 12) := box27686_15_gram811_run0Rows.map Grid.ofRows
private theorem box27686_15_gram811_run0_eq : (box27686_15_gram809_right.bind (run row27686Orientation.signs 32 0x63b8b39898b696756375978386717621984096b88675617521738073975387a184a14051954185418621762132a0984061a58573a273827381732173a07380735073a65376539143a072635287a184a18471a371437170313270)) = box27686_15_gram811_run0 := by decide +kernel

private def box27686_15_gram811_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram811_run0.bind (run row27686Orientation.signs 13 0x63b8b39898b696756375978386717621984096b8867561752173))).map Grid.toRows)
private def box27686_15_gram811_run32 : Option (Grid 12) := box27686_15_gram811_run32Rows.map Grid.ofRows
private theorem box27686_15_gram811_run32_eq : (box27686_15_gram811_run0.bind (run row27686Orientation.signs 13 0x63b8b39898b696756375978386717621984096b8867561752173)) = box27686_15_gram811_run32 := by decide +kernel

private theorem box27686_15_gram811_run : box27686_15_gram809_right.bind (run row27686Orientation.signs 45 0x63b8b39898b696756375978386717621984096b88675617521738073975387a184a14051954185418621762132a0984061a58573a273827381732173a07380735073a65376539143a072635287a184a18471a371437170313270) = box27686_15_gram811_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63b8b39898b696756375978386717621984096b88675617521738073975387a184a14051954185418621762132a0984061a58573a273827381732173a07380735073a65376539143a072635287a184a18471a371437170313270 box27686_15_gram811_run0_eq (box27686_15_gram811_run32_eq)

def box27686_15_gram811 : Tree 12 := .close 45 0x63b8b39898b696756375978386717621984096b88675617521738073975387a184a14051954185418621762132a0984061a58573a273827381732173a07380735073a65376539143a072635287a184a18471a371437170313270
private theorem box27686_15_gram811_checked : box27686_15_gram811.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram809_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram811_run (by decide +kernel)

def box27686_15_gram809 : Tree 12 := .split 18 0x817387a184a75273817387a153714031632043a7a2738173607287a175a154a1a471a371 3 7 (81250885017276) box27686_15_gram810 box27686_15_gram811
private theorem box27686_15_gram809_checked : box27686_15_gram809.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram805_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram809_run box27686_15_gram809_left_eq box27686_15_gram809_right_eq box27686_15_gram810_checked box27686_15_gram811_checked

def box27686_15_gram805 : Tree 12 := .split 6 0x3270817387a1547176517031 1 10 (102650048262244) box27686_15_gram806 box27686_15_gram809
private theorem box27686_15_gram805_checked : box27686_15_gram805.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram799_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram805_run box27686_15_gram805_left_eq box27686_15_gram805_right_eq box27686_15_gram806_checked box27686_15_gram809_checked

def box27686_15_gram799 : Tree 12 := .split 5 0x9230327087a3a3717031 1 7 (-33254500174424) box27686_15_gram800 box27686_15_gram805
private theorem box27686_15_gram799_checked : box27686_15_gram799.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram791_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram799_run box27686_15_gram799_left_eq box27686_15_gram799_right_eq box27686_15_gram800_checked box27686_15_gram805_checked

def box27686_15_gram791 : Tree 12 := .split 1 0x54a1 3 7 (75275052380290) box27686_15_gram792 box27686_15_gram799
theorem box27686_15_gram791_checked : box27686_15_gram791.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram775_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram791_run box27686_15_gram791_left_eq box27686_15_gram791_right_eq box27686_15_gram792_checked box27686_15_gram799_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
