module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_4_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram667_right.bind (run row27686Orientation.signs 7 0x2130321021732130321021733270))).map Grid.toRows)
private def box27686_4_gram681_run0 : Option (Grid 12) := box27686_4_gram681_run0Rows.map Grid.ofRows
private theorem box27686_4_gram681_run0_eq : (box27686_4_gram667_right.bind (run row27686Orientation.signs 7 0x2130321021732130321021733270)) = box27686_4_gram681_run0 := by decide +kernel

private theorem box27686_4_gram681_run : box27686_4_gram667_right.bind (run row27686Orientation.signs 7 0x2130321021732130321021733270) = box27686_4_gram681_run0 :=
  box27686_4_gram681_run0_eq

private def box27686_4_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram681_run0 0 0 1 7 (-39373272796631) false).map Grid.toRows)
private def box27686_4_gram681_left : Option (Grid 12) := box27686_4_gram681_leftRows.map Grid.ofRows
private theorem box27686_4_gram681_left_eq : splitChild? row27686Orientation.signs box27686_4_gram681_run0 0 0 1 7 (-39373272796631) false = box27686_4_gram681_left := by decide +kernel

private def box27686_4_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram681_run0 0 0 1 7 (-39373272796631) true).map Grid.toRows)
private def box27686_4_gram681_right : Option (Grid 12) := box27686_4_gram681_rightRows.map Grid.ofRows
private theorem box27686_4_gram681_right_eq : splitChild? row27686Orientation.signs box27686_4_gram681_run0 0 0 1 7 (-39373272796631) true = box27686_4_gram681_right := by decide +kernel

private theorem box27686_4_gram682_run : box27686_4_gram681_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram681_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram681_left

private def box27686_4_gram682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram681_left 0 0 1 10 (133852244287610) false).map Grid.toRows)
private def box27686_4_gram682_left : Option (Grid 12) := box27686_4_gram682_leftRows.map Grid.ofRows
private theorem box27686_4_gram682_left_eq : splitChild? row27686Orientation.signs box27686_4_gram681_left 0 0 1 10 (133852244287610) false = box27686_4_gram682_left := by decide +kernel

private def box27686_4_gram682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram681_left 0 0 1 10 (133852244287610) true).map Grid.toRows)
private def box27686_4_gram682_right : Option (Grid 12) := box27686_4_gram682_rightRows.map Grid.ofRows
private theorem box27686_4_gram682_right_eq : splitChild? row27686Orientation.signs box27686_4_gram681_left 0 0 1 10 (133852244287610) true = box27686_4_gram682_right := by decide +kernel

private def box27686_4_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram682_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_4_gram683_run0 : Option (Grid 12) := box27686_4_gram683_run0Rows.map Grid.ofRows
private theorem box27686_4_gram683_run0_eq : (box27686_4_gram682_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_4_gram683_run0 := by decide +kernel

private theorem box27686_4_gram683_run : box27686_4_gram682_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_4_gram683_run0 :=
  box27686_4_gram683_run0_eq

private def box27686_4_gram683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram683_run0 0 0 3 7 (47365958713137) false).map Grid.toRows)
private def box27686_4_gram683_left : Option (Grid 12) := box27686_4_gram683_leftRows.map Grid.ofRows
private theorem box27686_4_gram683_left_eq : splitChild? row27686Orientation.signs box27686_4_gram683_run0 0 0 3 7 (47365958713137) false = box27686_4_gram683_left := by decide +kernel

private def box27686_4_gram683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram683_run0 0 0 3 7 (47365958713137) true).map Grid.toRows)
private def box27686_4_gram683_right : Option (Grid 12) := box27686_4_gram683_rightRows.map Grid.ofRows
private theorem box27686_4_gram683_right_eq : splitChild? row27686Orientation.signs box27686_4_gram683_run0 0 0 3 7 (47365958713137) true = box27686_4_gram683_right := by decide +kernel

private def box27686_4_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram683_left.bind (run row27686Orientation.signs 27 0x61a5a62161a5a62161a5a62161a5a6212130a273217376536352321052732173615221303210527321736372213032102173a3715371))).map Grid.toRows)
private def box27686_4_gram684_run0 : Option (Grid 12) := box27686_4_gram684_run0Rows.map Grid.ofRows
private theorem box27686_4_gram684_run0_eq : (box27686_4_gram683_left.bind (run row27686Orientation.signs 27 0x61a5a62161a5a62161a5a62161a5a6212130a273217376536352321052732173615221303210527321736372213032102173a3715371)) = box27686_4_gram684_run0 := by decide +kernel

private theorem box27686_4_gram684_run : box27686_4_gram683_left.bind (run row27686Orientation.signs 27 0x61a5a62161a5a62161a5a62161a5a6212130a273217376536352321052732173615221303210527321736372213032102173a3715371) = box27686_4_gram684_run0 :=
  box27686_4_gram684_run0_eq

private def box27686_4_gram684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram684_run0 0 0 1 7 (-51183144233004) false).map Grid.toRows)
private def box27686_4_gram684_left : Option (Grid 12) := box27686_4_gram684_leftRows.map Grid.ofRows
private theorem box27686_4_gram684_left_eq : splitChild? row27686Orientation.signs box27686_4_gram684_run0 0 0 1 7 (-51183144233004) false = box27686_4_gram684_left := by decide +kernel

private def box27686_4_gram684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram684_run0 0 0 1 7 (-51183144233004) true).map Grid.toRows)
private def box27686_4_gram684_right : Option (Grid 12) := box27686_4_gram684_rightRows.map Grid.ofRows
private theorem box27686_4_gram684_right_eq : splitChild? row27686Orientation.signs box27686_4_gram684_run0 0 0 1 7 (-51183144233004) true = box27686_4_gram684_right := by decide +kernel

private def box27686_4_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram684_left.bind (run row27686Orientation.signs 16 0x86b996b898b698719671867197419731762161a587a321739143a3714371a621))).map Grid.toRows)
private def box27686_4_gram685_run0 : Option (Grid 12) := box27686_4_gram685_run0Rows.map Grid.ofRows
private theorem box27686_4_gram685_run0_eq : (box27686_4_gram684_left.bind (run row27686Orientation.signs 16 0x86b996b898b698719671867197419731762161a587a321739143a3714371a621)) = box27686_4_gram685_run0 := by decide +kernel

private theorem box27686_4_gram685_run : box27686_4_gram684_left.bind (run row27686Orientation.signs 16 0x86b996b898b698719671867197419731762161a587a321739143a3714371a621) = box27686_4_gram685_run0 :=
  box27686_4_gram685_run0_eq

def box27686_4_gram685 : Tree 12 := .close 16 0x86b996b898b698719671867197419731762161a587a321739143a3714371a621
private theorem box27686_4_gram685_checked : box27686_4_gram685.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram684_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram685_run (by decide +kernel)

private def box27686_4_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram684_right.bind (run row27686Orientation.signs 17 0x96b898b69871967186719731762121303210617587a32173914375a1a37143717621))).map Grid.toRows)
private def box27686_4_gram686_run0 : Option (Grid 12) := box27686_4_gram686_run0Rows.map Grid.ofRows
private theorem box27686_4_gram686_run0_eq : (box27686_4_gram684_right.bind (run row27686Orientation.signs 17 0x96b898b69871967186719731762121303210617587a32173914375a1a37143717621)) = box27686_4_gram686_run0 := by decide +kernel

private theorem box27686_4_gram686_run : box27686_4_gram684_right.bind (run row27686Orientation.signs 17 0x96b898b69871967186719731762121303210617587a32173914375a1a37143717621) = box27686_4_gram686_run0 :=
  box27686_4_gram686_run0_eq

def box27686_4_gram686 : Tree 12 := .close 17 0x96b898b69871967186719731762121303210617587a32173914375a1a37143717621
private theorem box27686_4_gram686_checked : box27686_4_gram686.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram684_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram686_run (by decide +kernel)

def box27686_4_gram684 : Tree 12 := .split 27 0x61a5a62161a5a62161a5a62161a5a6212130a273217376536352321052732173615221303210527321736372213032102173a3715371 1 7 (-51183144233004) box27686_4_gram685 box27686_4_gram686
private theorem box27686_4_gram684_checked : box27686_4_gram684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram683_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram684_run box27686_4_gram684_left_eq box27686_4_gram684_right_eq box27686_4_gram685_checked box27686_4_gram686_checked

private def box27686_4_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram683_right.bind (run row27686Orientation.signs 6 0x217321303210217332102173))).map Grid.toRows)
private def box27686_4_gram687_run0 : Option (Grid 12) := box27686_4_gram687_run0Rows.map Grid.ofRows
private theorem box27686_4_gram687_run0_eq : (box27686_4_gram683_right.bind (run row27686Orientation.signs 6 0x217321303210217332102173)) = box27686_4_gram687_run0 := by decide +kernel

private theorem box27686_4_gram687_run : box27686_4_gram683_right.bind (run row27686Orientation.signs 6 0x217321303210217332102173) = box27686_4_gram687_run0 :=
  box27686_4_gram687_run0_eq

private def box27686_4_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram687_run0 0 0 1 7 (-51183144233004) false).map Grid.toRows)
private def box27686_4_gram687_left : Option (Grid 12) := box27686_4_gram687_leftRows.map Grid.ofRows
private theorem box27686_4_gram687_left_eq : splitChild? row27686Orientation.signs box27686_4_gram687_run0 0 0 1 7 (-51183144233004) false = box27686_4_gram687_left := by decide +kernel

private def box27686_4_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram687_run0 0 0 1 7 (-51183144233004) true).map Grid.toRows)
private def box27686_4_gram687_right : Option (Grid 12) := box27686_4_gram687_rightRows.map Grid.ofRows
private theorem box27686_4_gram687_right_eq : splitChild? row27686Orientation.signs box27686_4_gram687_run0 0 0 1 7 (-51183144233004) true = box27686_4_gram687_right := by decide +kernel

private def box27686_4_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram687_left.bind (run row27686Orientation.signs 32 0x917661757632762063b960a996b8b398a6858573637287a185718741973190318621a940984084a79174978382738173807387a18741819384719840914081738073615284718741903184a091408493a9835273217380739871537197314031327087a3a0739143607275a1a471a37143717031))).map Grid.toRows)
private def box27686_4_gram688_run0 : Option (Grid 12) := box27686_4_gram688_run0Rows.map Grid.ofRows
private theorem box27686_4_gram688_run0_eq : (box27686_4_gram687_left.bind (run row27686Orientation.signs 32 0x917661757632762063b960a996b8b398a6858573637287a185718741973190318621a940984084a79174978382738173807387a18741819384719840914081738073615284718741903184a091408493a9835273217380739871537197314031327087a3a0739143607275a1a471a37143717031)) = box27686_4_gram688_run0 := by decide +kernel

private def box27686_4_gram688_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram688_run0.bind (run row27686Orientation.signs 26 0x917661757632762063b960a996b8b398a6858573637287a185718741973190318621a940984084a79174978382738173807387a1))).map Grid.toRows)
private def box27686_4_gram688_run32 : Option (Grid 12) := box27686_4_gram688_run32Rows.map Grid.ofRows
private theorem box27686_4_gram688_run32_eq : (box27686_4_gram688_run0.bind (run row27686Orientation.signs 26 0x917661757632762063b960a996b8b398a6858573637287a185718741973190318621a940984084a79174978382738173807387a1)) = box27686_4_gram688_run32 := by decide +kernel

private theorem box27686_4_gram688_run : box27686_4_gram687_left.bind (run row27686Orientation.signs 58 0x917661757632762063b960a996b8b398a6858573637287a185718741973190318621a940984084a79174978382738173807387a18741819384719840914081738073615284718741903184a091408493a9835273217380739871537197314031327087a3a0739143607275a1a471a37143717031) = box27686_4_gram688_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x917661757632762063b960a996b8b398a6858573637287a185718741973190318621a940984084a79174978382738173807387a18741819384719840914081738073615284718741903184a091408493a9835273217380739871537197314031327087a3a0739143607275a1a471a37143717031 box27686_4_gram688_run0_eq (box27686_4_gram688_run32_eq)

def box27686_4_gram688 : Tree 12 := .close 58 0x917661757632762063b960a996b8b398a6858573637287a185718741973190318621a940984084a79174978382738173807387a18741819384719840914081738073615284718741903184a091408493a9835273217380739871537197314031327087a3a0739143607275a1a471a37143717031
private theorem box27686_4_gram688_checked : box27686_4_gram688.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram687_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram688_run (by decide +kernel)

private def box27686_4_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram687_right.bind (run row27686Orientation.signs 32 0x90a898b6967186717621a94091402130321096b861a5a9839783a621862198402130321061a584938473a2738273817321738073a6537653635298715371973140312130321087a352732173a07391436372a07287a175a1a471a37153714371703121303210))).map Grid.toRows)
private def box27686_4_gram689_run0 : Option (Grid 12) := box27686_4_gram689_run0Rows.map Grid.ofRows
private theorem box27686_4_gram689_run0_eq : (box27686_4_gram687_right.bind (run row27686Orientation.signs 32 0x90a898b6967186717621a94091402130321096b861a5a9839783a621862198402130321061a584938473a2738273817321738073a6537653635298715371973140312130321087a352732173a07391436372a07287a175a1a471a37153714371703121303210)) = box27686_4_gram689_run0 := by decide +kernel

private def box27686_4_gram689_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram689_run0.bind (run row27686Orientation.signs 19 0x90a898b6967186717621a94091402130321096b861a5a9839783a621862198402130321061a5))).map Grid.toRows)
private def box27686_4_gram689_run32 : Option (Grid 12) := box27686_4_gram689_run32Rows.map Grid.ofRows
private theorem box27686_4_gram689_run32_eq : (box27686_4_gram689_run0.bind (run row27686Orientation.signs 19 0x90a898b6967186717621a94091402130321096b861a5a9839783a621862198402130321061a5)) = box27686_4_gram689_run32 := by decide +kernel

private theorem box27686_4_gram689_run : box27686_4_gram687_right.bind (run row27686Orientation.signs 51 0x90a898b6967186717621a94091402130321096b861a5a9839783a621862198402130321061a584938473a2738273817321738073a6537653635298715371973140312130321087a352732173a07391436372a07287a175a1a471a37153714371703121303210) = box27686_4_gram689_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x90a898b6967186717621a94091402130321096b861a5a9839783a621862198402130321061a584938473a2738273817321738073a6537653635298715371973140312130321087a352732173a07391436372a07287a175a1a471a37153714371703121303210 box27686_4_gram689_run0_eq (box27686_4_gram689_run32_eq)

def box27686_4_gram689 : Tree 12 := .close 51 0x90a898b6967186717621a94091402130321096b861a5a9839783a621862198402130321061a584938473a2738273817321738073a6537653635298715371973140312130321087a352732173a07391436372a07287a175a1a471a37153714371703121303210
private theorem box27686_4_gram689_checked : box27686_4_gram689.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram687_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram689_run (by decide +kernel)

def box27686_4_gram687 : Tree 12 := .split 6 0x217321303210217332102173 1 7 (-51183144233004) box27686_4_gram688 box27686_4_gram689
private theorem box27686_4_gram687_checked : box27686_4_gram687.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram683_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram687_run box27686_4_gram687_left_eq box27686_4_gram687_right_eq box27686_4_gram688_checked box27686_4_gram689_checked

def box27686_4_gram683 : Tree 12 := .split 4 0x437575a154a1a471 3 7 (47365958713137) box27686_4_gram684 box27686_4_gram687
private theorem box27686_4_gram683_checked : box27686_4_gram683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram682_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram683_run box27686_4_gram683_left_eq box27686_4_gram683_right_eq box27686_4_gram684_checked box27686_4_gram687_checked

private def box27686_4_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram682_right.bind (run row27686Orientation.signs 5 0x43a787a175a1a471a371))).map Grid.toRows)
private def box27686_4_gram690_run0 : Option (Grid 12) := box27686_4_gram690_run0Rows.map Grid.ofRows
private theorem box27686_4_gram690_run0_eq : (box27686_4_gram682_right.bind (run row27686Orientation.signs 5 0x43a787a175a1a471a371)) = box27686_4_gram690_run0 := by decide +kernel

private theorem box27686_4_gram690_run : box27686_4_gram682_right.bind (run row27686Orientation.signs 5 0x43a787a175a1a471a371) = box27686_4_gram690_run0 :=
  box27686_4_gram690_run0_eq

private def box27686_4_gram690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram690_run0 0 0 3 7 (47365958713137) false).map Grid.toRows)
private def box27686_4_gram690_left : Option (Grid 12) := box27686_4_gram690_leftRows.map Grid.ofRows
private theorem box27686_4_gram690_left_eq : splitChild? row27686Orientation.signs box27686_4_gram690_run0 0 0 3 7 (47365958713137) false = box27686_4_gram690_left := by decide +kernel

private def box27686_4_gram690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram690_run0 0 0 3 7 (47365958713137) true).map Grid.toRows)
private def box27686_4_gram690_right : Option (Grid 12) := box27686_4_gram690_rightRows.map Grid.ofRows
private theorem box27686_4_gram690_right_eq : splitChild? row27686Orientation.signs box27686_4_gram690_run0 0 0 3 7 (47365958713137) true = box27686_4_gram690_right := by decide +kernel

private def box27686_4_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram690_left.bind (run row27686Orientation.signs 32 0x61a5a6212130321061a52173a6212130321061a52173a6212130321061a5a273217391402130321021737653403121306320321043a787a321736072a371537143717031))).map Grid.toRows)
private def box27686_4_gram691_run0 : Option (Grid 12) := box27686_4_gram691_run0Rows.map Grid.ofRows
private theorem box27686_4_gram691_run0_eq : (box27686_4_gram690_left.bind (run row27686Orientation.signs 32 0x61a5a6212130321061a52173a6212130321061a52173a6212130321061a5a273217391402130321021737653403121306320321043a787a321736072a371537143717031)) = box27686_4_gram691_run0 := by decide +kernel

private def box27686_4_gram691_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram691_run0.bind (run row27686Orientation.signs 2 0x61a5a621))).map Grid.toRows)
private def box27686_4_gram691_run32 : Option (Grid 12) := box27686_4_gram691_run32Rows.map Grid.ofRows
private theorem box27686_4_gram691_run32_eq : (box27686_4_gram691_run0.bind (run row27686Orientation.signs 2 0x61a5a621)) = box27686_4_gram691_run32 := by decide +kernel

private theorem box27686_4_gram691_run : box27686_4_gram690_left.bind (run row27686Orientation.signs 34 0x61a5a6212130321061a52173a6212130321061a52173a6212130321061a5a273217391402130321021737653403121306320321043a787a321736072a371537143717031) = box27686_4_gram691_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x61a5a6212130321061a52173a6212130321061a52173a6212130321061a5a273217391402130321021737653403121306320321043a787a321736072a371537143717031 box27686_4_gram691_run0_eq (box27686_4_gram691_run32_eq)

private def box27686_4_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram691_run32 0 0 1 7 (-51183144233004) false).map Grid.toRows)
private def box27686_4_gram691_left : Option (Grid 12) := box27686_4_gram691_leftRows.map Grid.ofRows
private theorem box27686_4_gram691_left_eq : splitChild? row27686Orientation.signs box27686_4_gram691_run32 0 0 1 7 (-51183144233004) false = box27686_4_gram691_left := by decide +kernel

private def box27686_4_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram691_run32 0 0 1 7 (-51183144233004) true).map Grid.toRows)
private def box27686_4_gram691_right : Option (Grid 12) := box27686_4_gram691_rightRows.map Grid.ofRows
private theorem box27686_4_gram691_right_eq : splitChild? row27686Orientation.signs box27686_4_gram691_run32 0 0 1 7 (-51183144233004) true = box27686_4_gram691_right := by decide +kernel

private def box27686_4_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram691_left.bind (run row27686Orientation.signs 32 0x76326371763132a063b9b39898b661a5a693a983a273a073a3829671637182619741973186217621a94098409140321086b998b661a5827321739671a0519741504197319031a6218621762198409140321084a761a587a38493a273827321738073914354717051a34150314031a6219840321084a743a787a3a273217380735073a07275a1a471a3715371437170313210))).map Grid.toRows)
private def box27686_4_gram692_run0 : Option (Grid 12) := box27686_4_gram692_run0Rows.map Grid.ofRows
private theorem box27686_4_gram692_run0_eq : (box27686_4_gram691_left.bind (run row27686Orientation.signs 32 0x76326371763132a063b9b39898b661a5a693a983a273a073a3829671637182619741973186217621a94098409140321086b998b661a5827321739671a0519741504197319031a6218621762198409140321084a761a587a38493a273827321738073914354717051a34150314031a6219840321084a743a787a3a273217380735073a07275a1a471a3715371437170313210)) = box27686_4_gram692_run0 := by decide +kernel

private def box27686_4_gram692_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram692_run0.bind (run row27686Orientation.signs 32 0x76326371763132a063b9b39898b661a5a693a983a273a073a3829671637182619741973186217621a94098409140321086b998b661a5827321739671a0519741504197319031a62186217621984091403210))).map Grid.toRows)
private def box27686_4_gram692_run32 : Option (Grid 12) := box27686_4_gram692_run32Rows.map Grid.ofRows
private theorem box27686_4_gram692_run32_eq : (box27686_4_gram692_run0.bind (run row27686Orientation.signs 32 0x76326371763132a063b9b39898b661a5a693a983a273a073a3829671637182619741973186217621a94098409140321086b998b661a5827321739671a0519741504197319031a62186217621984091403210)) = box27686_4_gram692_run32 := by decide +kernel

private def box27686_4_gram692_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram692_run32.bind (run row27686Orientation.signs 9 0x76326371763132a063b9b39898b661a5a693))).map Grid.toRows)
private def box27686_4_gram692_run64 : Option (Grid 12) := box27686_4_gram692_run64Rows.map Grid.ofRows
private theorem box27686_4_gram692_run64_eq : (box27686_4_gram692_run32.bind (run row27686Orientation.signs 9 0x76326371763132a063b9b39898b661a5a693)) = box27686_4_gram692_run64 := by decide +kernel

private theorem box27686_4_gram692_run : box27686_4_gram691_left.bind (run row27686Orientation.signs 73 0x76326371763132a063b9b39898b661a5a693a983a273a073a3829671637182619741973186217621a94098409140321086b998b661a5827321739671a0519741504197319031a6218621762198409140321084a761a587a38493a273827321738073914354717051a34150314031a6219840321084a743a787a3a273217380735073a07275a1a471a3715371437170313210) = box27686_4_gram692_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x76326371763132a063b9b39898b661a5a693a983a273a073a3829671637182619741973186217621a94098409140321086b998b661a5827321739671a0519741504197319031a6218621762198409140321084a761a587a38493a273827321738073914354717051a34150314031a6219840321084a743a787a3a273217380735073a07275a1a471a3715371437170313210 box27686_4_gram692_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x76326371763132a063b9b39898b661a5a693a983a273a073a3829671637182619741973186217621a94098409140321086b998b661a5827321739671a0519741504197319031a62186217621984091403210 box27686_4_gram692_run32_eq (box27686_4_gram692_run64_eq))

def box27686_4_gram692 : Tree 12 := .close 73 0x76326371763132a063b9b39898b661a5a693a983a273a073a3829671637182619741973186217621a94098409140321086b998b661a5827321739671a0519741504197319031a6218621762198409140321084a761a587a38493a273827321738073914354717051a34150314031a6219840321084a743a787a3a273217380735073a07275a1a471a3715371437170313210
private theorem box27686_4_gram692_checked : box27686_4_gram692.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram691_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram692_run (by decide +kernel)

private def box27686_4_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram691_right.bind (run row27686Orientation.signs 32 0x765353627632321063b9b39898b6637575a352732173985395439671867195715471537197317621213032106175957487a375a38573217391435471a371537143717621))).map Grid.toRows)
private def box27686_4_gram693_run0 : Option (Grid 12) := box27686_4_gram693_run0Rows.map Grid.ofRows
private theorem box27686_4_gram693_run0_eq : (box27686_4_gram691_right.bind (run row27686Orientation.signs 32 0x765353627632321063b9b39898b6637575a352732173985395439671867195715471537197317621213032106175957487a375a38573217391435471a371537143717621)) = box27686_4_gram693_run0 := by decide +kernel

private def box27686_4_gram693_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram693_run0.bind (run row27686Orientation.signs 2 0x76535362))).map Grid.toRows)
private def box27686_4_gram693_run32 : Option (Grid 12) := box27686_4_gram693_run32Rows.map Grid.ofRows
private theorem box27686_4_gram693_run32_eq : (box27686_4_gram693_run0.bind (run row27686Orientation.signs 2 0x76535362)) = box27686_4_gram693_run32 := by decide +kernel

private theorem box27686_4_gram693_run : box27686_4_gram691_right.bind (run row27686Orientation.signs 34 0x765353627632321063b9b39898b6637575a352732173985395439671867195715471537197317621213032106175957487a375a38573217391435471a371537143717621) = box27686_4_gram693_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x765353627632321063b9b39898b6637575a352732173985395439671867195715471537197317621213032106175957487a375a38573217391435471a371537143717621 box27686_4_gram693_run0_eq (box27686_4_gram693_run32_eq)

def box27686_4_gram693 : Tree 12 := .close 34 0x765353627632321063b9b39898b6637575a352732173985395439671867195715471537197317621213032106175957487a375a38573217391435471a371537143717621
private theorem box27686_4_gram693_checked : box27686_4_gram693.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram691_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram693_run (by decide +kernel)

def box27686_4_gram691 : Tree 12 := .split 34 0x61a5a6212130321061a52173a6212130321061a52173a6212130321061a5a273217391402130321021737653403121306320321043a787a321736072a371537143717031 1 7 (-51183144233004) box27686_4_gram692 box27686_4_gram693
private theorem box27686_4_gram691_checked : box27686_4_gram691.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram690_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram691_run box27686_4_gram691_left_eq box27686_4_gram691_right_eq box27686_4_gram692_checked box27686_4_gram693_checked

private def box27686_4_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram690_right.bind (run row27686Orientation.signs 7 0x2173213032102173213032102173))).map Grid.toRows)
private def box27686_4_gram694_run0 : Option (Grid 12) := box27686_4_gram694_run0Rows.map Grid.ofRows
private theorem box27686_4_gram694_run0_eq : (box27686_4_gram690_right.bind (run row27686Orientation.signs 7 0x2173213032102173213032102173)) = box27686_4_gram694_run0 := by decide +kernel

private theorem box27686_4_gram694_run : box27686_4_gram690_right.bind (run row27686Orientation.signs 7 0x2173213032102173213032102173) = box27686_4_gram694_run0 :=
  box27686_4_gram694_run0_eq

private def box27686_4_gram694_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram694_run0 0 0 1 7 (-51183144233004) false).map Grid.toRows)
private def box27686_4_gram694_left : Option (Grid 12) := box27686_4_gram694_leftRows.map Grid.ofRows
private theorem box27686_4_gram694_left_eq : splitChild? row27686Orientation.signs box27686_4_gram694_run0 0 0 1 7 (-51183144233004) false = box27686_4_gram694_left := by decide +kernel

private def box27686_4_gram694_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram694_run0 0 0 1 7 (-51183144233004) true).map Grid.toRows)
private def box27686_4_gram694_right : Option (Grid 12) := box27686_4_gram694_rightRows.map Grid.ofRows
private theorem box27686_4_gram694_right_eq : splitChild? row27686Orientation.signs box27686_4_gram694_run0 0 0 1 7 (-51183144233004) true = box27686_4_gram694_right := by decide +kernel

private def box27686_4_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram694_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b68621984086b984a798b687328091967163718261862186b998b661a582732173967197419731a6218621762132a0984061a58493a273827321739031a62132a09840914061a5a2732173a05190315031a62132a0914061a5a27321738073a6537653914363525371403132a084a743a787a3a2735273a07350736372a07275a1a471a3715371437170313210))).map Grid.toRows)
private def box27686_4_gram695_run0 : Option (Grid 12) := box27686_4_gram695_run0Rows.map Grid.ofRows
private theorem box27686_4_gram695_run0_eq : (box27686_4_gram694_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b68621984086b984a798b687328091967163718261862186b998b661a582732173967197419731a6218621762132a0984061a58493a273827321739031a62132a09840914061a5a2732173a05190315031a62132a0914061a5a27321738073a6537653914363525371403132a084a743a787a3a2735273a07350736372a07275a1a471a3715371437170313210)) = box27686_4_gram695_run0 := by decide +kernel

private def box27686_4_gram695_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram695_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b68621984086b984a798b687328091967163718261862186b998b661a582732173967197419731a6218621762132a0984061a58493a273827321739031a62132a09840914061a5a2732173a051))).map Grid.toRows)
private def box27686_4_gram695_run32 : Option (Grid 12) := box27686_4_gram695_run32Rows.map Grid.ofRows
private theorem box27686_4_gram695_run32_eq : (box27686_4_gram695_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b68621984086b984a798b687328091967163718261862186b998b661a582732173967197419731a6218621762132a0984061a58493a273827321739031a62132a09840914061a5a2732173a051)) = box27686_4_gram695_run32 := by decide +kernel

private def box27686_4_gram695_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram695_run32.bind (run row27686Orientation.signs 10 0x63b996b8b39898b68621984086b984a798b68732))).map Grid.toRows)
private def box27686_4_gram695_run64 : Option (Grid 12) := box27686_4_gram695_run64Rows.map Grid.ofRows
private theorem box27686_4_gram695_run64_eq : (box27686_4_gram695_run32.bind (run row27686Orientation.signs 10 0x63b996b8b39898b68621984086b984a798b68732)) = box27686_4_gram695_run64 := by decide +kernel

private theorem box27686_4_gram695_run : box27686_4_gram694_left.bind (run row27686Orientation.signs 74 0x63b996b8b39898b68621984086b984a798b687328091967163718261862186b998b661a582732173967197419731a6218621762132a0984061a58493a273827321739031a62132a09840914061a5a2732173a05190315031a62132a0914061a5a27321738073a6537653914363525371403132a084a743a787a3a2735273a07350736372a07275a1a471a3715371437170313210) = box27686_4_gram695_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x63b996b8b39898b68621984086b984a798b687328091967163718261862186b998b661a582732173967197419731a6218621762132a0984061a58493a273827321739031a62132a09840914061a5a2732173a05190315031a62132a0914061a5a27321738073a6537653914363525371403132a084a743a787a3a2735273a07350736372a07275a1a471a3715371437170313210 box27686_4_gram695_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x63b996b8b39898b68621984086b984a798b687328091967163718261862186b998b661a582732173967197419731a6218621762132a0984061a58493a273827321739031a62132a09840914061a5a2732173a051 box27686_4_gram695_run32_eq (box27686_4_gram695_run64_eq))

def box27686_4_gram695 : Tree 12 := .close 74 0x63b996b8b39898b68621984086b984a798b687328091967163718261862186b998b661a582732173967197419731a6218621762132a0984061a58493a273827321739031a62132a09840914061a5a2732173a05190315031a62132a0914061a5a27321738073a6537653914363525371403132a084a743a787a3a2735273a07350736372a07275a1a471a3715371437170313210
private theorem box27686_4_gram695_checked : box27686_4_gram695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram694_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram695_run (by decide +kernel)

private def box27686_4_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram694_right.bind (run row27686Orientation.signs 32 0x7362763132a063b9b39898b6617575a3a273a073a382a372967182618621762132a086b998b661a5a27382732173a0739853a67196718671826197318621762132a09140617587a38573a27382732173a372762132a0617587a3a2732173a073a37270515041762132a061a5a2732173a073a65376539543635295715471537170519731403132a09574a2735273a073507391436372a07287a175a15471a3715371437170313210))).map Grid.toRows)
private def box27686_4_gram696_run0 : Option (Grid 12) := box27686_4_gram696_run0Rows.map Grid.ofRows
private theorem box27686_4_gram696_run0_eq : (box27686_4_gram694_right.bind (run row27686Orientation.signs 32 0x7362763132a063b9b39898b6617575a3a273a073a382a372967182618621762132a086b998b661a5a27382732173a0739853a67196718671826197318621762132a09140617587a38573a27382732173a372762132a0617587a3a2732173a073a37270515041762132a061a5a2732173a073a65376539543635295715471537170519731403132a09574a2735273a073507391436372a07287a175a15471a3715371437170313210)) = box27686_4_gram696_run0 := by decide +kernel

private def box27686_4_gram696_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram696_run0.bind (run row27686Orientation.signs 32 0x7362763132a063b9b39898b6617575a3a273a073a382a372967182618621762132a086b998b661a5a27382732173a0739853a67196718671826197318621762132a09140617587a38573a27382732173a372762132a0617587a3a2732173a073a372705150417621))).map Grid.toRows)
private def box27686_4_gram696_run32 : Option (Grid 12) := box27686_4_gram696_run32Rows.map Grid.ofRows
private theorem box27686_4_gram696_run32_eq : (box27686_4_gram696_run0.bind (run row27686Orientation.signs 32 0x7362763132a063b9b39898b6617575a3a273a073a382a372967182618621762132a086b998b661a5a27382732173a0739853a67196718671826197318621762132a09140617587a38573a27382732173a372762132a0617587a3a2732173a073a372705150417621)) = box27686_4_gram696_run32 := by decide +kernel

private def box27686_4_gram696_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram696_run32.bind (run row27686Orientation.signs 20 0x7362763132a063b9b39898b6617575a3a273a073a382a372967182618621762132a086b998b661a5))).map Grid.toRows)
private def box27686_4_gram696_run64 : Option (Grid 12) := box27686_4_gram696_run64Rows.map Grid.ofRows
private theorem box27686_4_gram696_run64_eq : (box27686_4_gram696_run32.bind (run row27686Orientation.signs 20 0x7362763132a063b9b39898b6617575a3a273a073a382a372967182618621762132a086b998b661a5)) = box27686_4_gram696_run64 := by decide +kernel

private theorem box27686_4_gram696_run : box27686_4_gram694_right.bind (run row27686Orientation.signs 84 0x7362763132a063b9b39898b6617575a3a273a073a382a372967182618621762132a086b998b661a5a27382732173a0739853a67196718671826197318621762132a09140617587a38573a27382732173a372762132a0617587a3a2732173a073a37270515041762132a061a5a2732173a073a65376539543635295715471537170519731403132a09574a2735273a073507391436372a07287a175a15471a3715371437170313210) = box27686_4_gram696_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0x7362763132a063b9b39898b6617575a3a273a073a382a372967182618621762132a086b998b661a5a27382732173a0739853a67196718671826197318621762132a09140617587a38573a27382732173a372762132a0617587a3a2732173a073a37270515041762132a061a5a2732173a073a65376539543635295715471537170519731403132a09574a2735273a073507391436372a07287a175a15471a3715371437170313210 box27686_4_gram696_run0_eq (run_from_eq row27686Orientation.signs 32 20 0x7362763132a063b9b39898b6617575a3a273a073a382a372967182618621762132a086b998b661a5a27382732173a0739853a67196718671826197318621762132a09140617587a38573a27382732173a372762132a0617587a3a2732173a073a372705150417621 box27686_4_gram696_run32_eq (box27686_4_gram696_run64_eq))

def box27686_4_gram696 : Tree 12 := .close 84 0x7362763132a063b9b39898b6617575a3a273a073a382a372967182618621762132a086b998b661a5a27382732173a0739853a67196718671826197318621762132a09140617587a38573a27382732173a372762132a0617587a3a2732173a073a37270515041762132a061a5a2732173a073a65376539543635295715471537170519731403132a09574a2735273a073507391436372a07287a175a15471a3715371437170313210
private theorem box27686_4_gram696_checked : box27686_4_gram696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram694_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram696_run (by decide +kernel)

def box27686_4_gram694 : Tree 12 := .split 7 0x2173213032102173213032102173 1 7 (-51183144233004) box27686_4_gram695 box27686_4_gram696
private theorem box27686_4_gram694_checked : box27686_4_gram694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram690_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram694_run box27686_4_gram694_left_eq box27686_4_gram694_right_eq box27686_4_gram695_checked box27686_4_gram696_checked

def box27686_4_gram690 : Tree 12 := .split 5 0x43a787a175a1a471a371 3 7 (47365958713137) box27686_4_gram691 box27686_4_gram694
private theorem box27686_4_gram690_checked : box27686_4_gram690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram682_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram690_run box27686_4_gram690_left_eq box27686_4_gram690_right_eq box27686_4_gram691_checked box27686_4_gram694_checked

def box27686_4_gram682 : Tree 12 := .split 0 0x0 1 10 (133852244287610) box27686_4_gram683 box27686_4_gram690
private theorem box27686_4_gram682_checked : box27686_4_gram682.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram681_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram682_run box27686_4_gram682_left_eq box27686_4_gram682_right_eq box27686_4_gram683_checked box27686_4_gram690_checked

private def box27686_4_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram681_right.bind (run row27686Orientation.signs 24 0x321061a5a27321303210213032107032213032102130632032102173213032102173a0725471a3714371703121303210))).map Grid.toRows)
private def box27686_4_gram697_run0 : Option (Grid 12) := box27686_4_gram697_run0Rows.map Grid.ofRows
private theorem box27686_4_gram697_run0_eq : (box27686_4_gram681_right.bind (run row27686Orientation.signs 24 0x321061a5a27321303210213032107032213032102130632032102173213032102173a0725471a3714371703121303210)) = box27686_4_gram697_run0 := by decide +kernel

private theorem box27686_4_gram697_run : box27686_4_gram681_right.bind (run row27686Orientation.signs 24 0x321061a5a27321303210213032107032213032102130632032102173213032102173a0725471a3714371703121303210) = box27686_4_gram697_run0 :=
  box27686_4_gram697_run0_eq

private def box27686_4_gram697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram697_run0 0 0 1 10 (133852244287610) false).map Grid.toRows)
private def box27686_4_gram697_left : Option (Grid 12) := box27686_4_gram697_leftRows.map Grid.ofRows
private theorem box27686_4_gram697_left_eq : splitChild? row27686Orientation.signs box27686_4_gram697_run0 0 0 1 10 (133852244287610) false = box27686_4_gram697_left := by decide +kernel

private def box27686_4_gram697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram697_run0 0 0 1 10 (133852244287610) true).map Grid.toRows)
private def box27686_4_gram697_right : Option (Grid 12) := box27686_4_gram697_rightRows.map Grid.ofRows
private theorem box27686_4_gram697_right_eq : splitChild? row27686Orientation.signs box27686_4_gram697_run0 0 0 1 10 (133852244287610) true = box27686_4_gram697_right := by decide +kernel

private def box27686_4_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram697_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6617575a3a382867182619840964084a76475617587a375a380a3a273a07380a2a382873264a16471537182614031a621a321602143a7617575a3a273a073a38282a153718261a321617575a3a273a38253718261617575a3a273a38282a18271826161a587a3a273a382a6718271826161a587a3a273a382a671826161a58273a6718671876161a5a6716175762161a553718271a62161a587a3a273827387a175a154a1a471a371a621))).map Grid.toRows)
private def box27686_4_gram698_run0 : Option (Grid 12) := box27686_4_gram698_run0Rows.map Grid.ofRows
private theorem box27686_4_gram698_run0_eq : (box27686_4_gram697_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6617575a3a382867182619840964084a76475617587a375a380a3a273a07380a2a382873264a16471537182614031a621a321602143a7617575a3a273a073a38282a153718261a321617575a3a273a38253718261617575a3a273a38282a18271826161a587a3a273a382a6718271826161a587a3a273a382a671826161a58273a6718671876161a5a6716175762161a553718271a62161a587a3a273827387a175a154a1a471a371a621)) = box27686_4_gram698_run0 := by decide +kernel

private def box27686_4_gram698_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram698_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6617575a3a382867182619840964084a76475617587a375a380a3a273a07380a2a382873264a16471537182614031a621a321602143a7617575a3a273a073a38282a153718261a321617575a3a273a38253718261617575a3a273a38282a18271826161a587a3a273a382))).map Grid.toRows)
private def box27686_4_gram698_run32 : Option (Grid 12) := box27686_4_gram698_run32Rows.map Grid.ofRows
private theorem box27686_4_gram698_run32_eq : (box27686_4_gram698_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6617575a3a382867182619840964084a76475617587a375a380a3a273a07380a2a382873264a16471537182614031a621a321602143a7617575a3a273a073a38282a153718261a321617575a3a273a38253718261617575a3a273a38282a18271826161a587a3a273a382)) = box27686_4_gram698_run32 := by decide +kernel

private def box27686_4_gram698_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram698_run32.bind (run row27686Orientation.signs 25 0x63b996b8b39898b6617575a3a382867182619840964084a76475617587a375a380a3a273a07380a2a382873264a164715371))).map Grid.toRows)
private def box27686_4_gram698_run64 : Option (Grid 12) := box27686_4_gram698_run64Rows.map Grid.ofRows
private theorem box27686_4_gram698_run64_eq : (box27686_4_gram698_run32.bind (run row27686Orientation.signs 25 0x63b996b8b39898b6617575a3a382867182619840964084a76475617587a375a380a3a273a07380a2a382873264a164715371)) = box27686_4_gram698_run64 := by decide +kernel

private theorem box27686_4_gram698_run : box27686_4_gram697_left.bind (run row27686Orientation.signs 89 0x63b996b8b39898b6617575a3a382867182619840964084a76475617587a375a380a3a273a07380a2a382873264a16471537182614031a621a321602143a7617575a3a273a073a38282a153718261a321617575a3a273a38253718261617575a3a273a38282a18271826161a587a3a273a382a6718271826161a587a3a273a382a671826161a58273a6718671876161a5a6716175762161a553718271a62161a587a3a273827387a175a154a1a471a371a621) = box27686_4_gram698_run64 :=
  run_from_eq row27686Orientation.signs 32 57 0x63b996b8b39898b6617575a3a382867182619840964084a76475617587a375a380a3a273a07380a2a382873264a16471537182614031a621a321602143a7617575a3a273a073a38282a153718261a321617575a3a273a38253718261617575a3a273a38282a18271826161a587a3a273a382a6718271826161a587a3a273a382a671826161a58273a6718671876161a5a6716175762161a553718271a62161a587a3a273827387a175a154a1a471a371a621 box27686_4_gram698_run0_eq (run_from_eq row27686Orientation.signs 32 25 0x63b996b8b39898b6617575a3a382867182619840964084a76475617587a375a380a3a273a07380a2a382873264a16471537182614031a621a321602143a7617575a3a273a073a38282a153718261a321617575a3a273a38253718261617575a3a273a38282a18271826161a587a3a273a382 box27686_4_gram698_run32_eq (box27686_4_gram698_run64_eq))

private def box27686_4_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram698_run64 0 0 3 7 (47365958713137) false).map Grid.toRows)
private def box27686_4_gram698_left : Option (Grid 12) := box27686_4_gram698_leftRows.map Grid.ofRows
private theorem box27686_4_gram698_left_eq : splitChild? row27686Orientation.signs box27686_4_gram698_run64 0 0 3 7 (47365958713137) false = box27686_4_gram698_left := by decide +kernel

private def box27686_4_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram698_run64 0 0 3 7 (47365958713137) true).map Grid.toRows)
private def box27686_4_gram698_right : Option (Grid 12) := box27686_4_gram698_rightRows.map Grid.ofRows
private theorem box27686_4_gram698_right_eq : splitChild? row27686Orientation.signs box27686_4_gram698_run64 0 0 3 7 (47365958713137) true = box27686_4_gram698_right := by decide +kernel

private def box27686_4_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram698_left.bind (run row27686Orientation.signs 3 0x736263717631))).map Grid.toRows)
private def box27686_4_gram699_run0 : Option (Grid 12) := box27686_4_gram699_run0Rows.map Grid.ofRows
private theorem box27686_4_gram699_run0_eq : (box27686_4_gram698_left.bind (run row27686Orientation.signs 3 0x736263717631)) = box27686_4_gram699_run0 := by decide +kernel

private theorem box27686_4_gram699_run : box27686_4_gram698_left.bind (run row27686Orientation.signs 3 0x736263717631) = box27686_4_gram699_run0 :=
  box27686_4_gram699_run0_eq

def box27686_4_gram699 : Tree 12 := .close 3 0x736263717631
private theorem box27686_4_gram699_checked : box27686_4_gram699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram698_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram699_run (by decide +kernel)

private def box27686_4_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram698_right.bind (run row27686Orientation.signs 5 0x76537632537163416490))).map Grid.toRows)
private def box27686_4_gram700_run0 : Option (Grid 12) := box27686_4_gram700_run0Rows.map Grid.ofRows
private theorem box27686_4_gram700_run0_eq : (box27686_4_gram698_right.bind (run row27686Orientation.signs 5 0x76537632537163416490)) = box27686_4_gram700_run0 := by decide +kernel

private theorem box27686_4_gram700_run : box27686_4_gram698_right.bind (run row27686Orientation.signs 5 0x76537632537163416490) = box27686_4_gram700_run0 :=
  box27686_4_gram700_run0_eq

def box27686_4_gram700 : Tree 12 := .close 5 0x76537632537163416490
private theorem box27686_4_gram700_checked : box27686_4_gram700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram698_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram700_run (by decide +kernel)

def box27686_4_gram698 : Tree 12 := .split 89 0x63b996b8b39898b6617575a3a382867182619840964084a76475617587a375a380a3a273a07380a2a382873264a16471537182614031a621a321602143a7617575a3a273a073a38282a153718261a321617575a3a273a38253718261617575a3a273a38282a18271826161a587a3a273a382a6718271826161a587a3a273a382a671826161a58273a6718671876161a5a6716175762161a553718271a62161a587a3a273827387a175a154a1a471a371a621 3 7 (47365958713137) box27686_4_gram699 box27686_4_gram700
private theorem box27686_4_gram698_checked : box27686_4_gram698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram697_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram698_run box27686_4_gram698_left_eq box27686_4_gram698_right_eq box27686_4_gram699_checked box27686_4_gram700_checked

private def box27686_4_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram697_right.bind (run row27686Orientation.signs 25 0x75a3647153718261602161a575a3a672867153716451762161a575a34031a62143a761a5a974a273827354a182a1a371a451))).map Grid.toRows)
private def box27686_4_gram701_run0 : Option (Grid 12) := box27686_4_gram701_run0Rows.map Grid.ofRows
private theorem box27686_4_gram701_run0_eq : (box27686_4_gram697_right.bind (run row27686Orientation.signs 25 0x75a3647153718261602161a575a3a672867153716451762161a575a34031a62143a761a5a974a273827354a182a1a371a451)) = box27686_4_gram701_run0 := by decide +kernel

private theorem box27686_4_gram701_run : box27686_4_gram697_right.bind (run row27686Orientation.signs 25 0x75a3647153718261602161a575a3a672867153716451762161a575a34031a62143a761a5a974a273827354a182a1a371a451) = box27686_4_gram701_run0 :=
  box27686_4_gram701_run0_eq

private def box27686_4_gram701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram701_run0 0 0 3 7 (47365958713137) false).map Grid.toRows)
private def box27686_4_gram701_left : Option (Grid 12) := box27686_4_gram701_leftRows.map Grid.ofRows
private theorem box27686_4_gram701_left_eq : splitChild? row27686Orientation.signs box27686_4_gram701_run0 0 0 3 7 (47365958713137) false = box27686_4_gram701_left := by decide +kernel

private def box27686_4_gram701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram701_run0 0 0 3 7 (47365958713137) true).map Grid.toRows)
private def box27686_4_gram701_right : Option (Grid 12) := box27686_4_gram701_rightRows.map Grid.ofRows
private theorem box27686_4_gram701_right_eq : splitChild? row27686Orientation.signs box27686_4_gram701_run0 0 0 3 7 (47365958713137) true = box27686_4_gram701_right := by decide +kernel

private def box27686_4_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram701_left.bind (run row27686Orientation.signs 32 0xb17661a5b79497a3b193b783a963a65376539143a382a372b1628732a632763253714361826164909160a9402130321063b8b39843a798b66375617575a390a3a2738273a073a382a372a072713270328671537182718261403176216021a94096402130321043a76475617587a375a3a2732173a0737032a37153717031))).map Grid.toRows)
private def box27686_4_gram702_run0 : Option (Grid 12) := box27686_4_gram702_run0Rows.map Grid.ofRows
private theorem box27686_4_gram702_run0_eq : (box27686_4_gram701_left.bind (run row27686Orientation.signs 32 0xb17661a5b79497a3b193b783a963a65376539143a382a372b1628732a632763253714361826164909160a9402130321063b8b39843a798b66375617575a390a3a2738273a073a382a372a072713270328671537182718261403176216021a94096402130321043a76475617587a375a3a2732173a0737032a37153717031)) = box27686_4_gram702_run0 := by decide +kernel

private def box27686_4_gram702_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram702_run0.bind (run row27686Orientation.signs 31 0xb17661a5b79497a3b193b783a963a65376539143a382a372b1628732a632763253714361826164909160a9402130321063b8b39843a798b66375617575a3))).map Grid.toRows)
private def box27686_4_gram702_run32 : Option (Grid 12) := box27686_4_gram702_run32Rows.map Grid.ofRows
private theorem box27686_4_gram702_run32_eq : (box27686_4_gram702_run0.bind (run row27686Orientation.signs 31 0xb17661a5b79497a3b193b783a963a65376539143a382a372b1628732a632763253714361826164909160a9402130321063b8b39843a798b66375617575a3)) = box27686_4_gram702_run32 := by decide +kernel

private theorem box27686_4_gram702_run : box27686_4_gram701_left.bind (run row27686Orientation.signs 63 0xb17661a5b79497a3b193b783a963a65376539143a382a372b1628732a632763253714361826164909160a9402130321063b8b39843a798b66375617575a390a3a2738273a073a382a372a072713270328671537182718261403176216021a94096402130321043a76475617587a375a3a2732173a0737032a37153717031) = box27686_4_gram702_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0xb17661a5b79497a3b193b783a963a65376539143a382a372b1628732a632763253714361826164909160a9402130321063b8b39843a798b66375617575a390a3a2738273a073a382a372a072713270328671537182718261403176216021a94096402130321043a76475617587a375a3a2732173a0737032a37153717031 box27686_4_gram702_run0_eq (box27686_4_gram702_run32_eq)

def box27686_4_gram702 : Tree 12 := .close 63 0xb17661a5b79497a3b193b783a963a65376539143a382a372b1628732a632763253714361826164909160a9402130321063b8b39843a798b66375617575a390a3a2738273a073a382a372a072713270328671537182718261403176216021a94096402130321043a76475617587a375a3a2732173a0737032a37153717031
private theorem box27686_4_gram702_checked : box27686_4_gram702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram701_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram702_run (by decide +kernel)

private def box27686_4_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram701_right.bind (run row27686Orientation.signs 17 0x63b996b8b39898b6867163719840964084a7647587a375a380a3a073a3728732a371))).map Grid.toRows)
private def box27686_4_gram703_run0 : Option (Grid 12) := box27686_4_gram703_run0Rows.map Grid.ofRows
private theorem box27686_4_gram703_run0_eq : (box27686_4_gram701_right.bind (run row27686Orientation.signs 17 0x63b996b8b39898b6867163719840964084a7647587a375a380a3a073a3728732a371)) = box27686_4_gram703_run0 := by decide +kernel

private theorem box27686_4_gram703_run : box27686_4_gram701_right.bind (run row27686Orientation.signs 17 0x63b996b8b39898b6867163719840964084a7647587a375a380a3a073a3728732a371) = box27686_4_gram703_run0 :=
  box27686_4_gram703_run0_eq

def box27686_4_gram703 : Tree 12 := .close 17 0x63b996b8b39898b6867163719840964084a7647587a375a380a3a073a3728732a371
private theorem box27686_4_gram703_checked : box27686_4_gram703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram701_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram703_run (by decide +kernel)

def box27686_4_gram701 : Tree 12 := .split 25 0x75a3647153718261602161a575a3a672867153716451762161a575a34031a62143a761a5a974a273827354a182a1a371a451 3 7 (47365958713137) box27686_4_gram702 box27686_4_gram703
private theorem box27686_4_gram701_checked : box27686_4_gram701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram697_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram701_run box27686_4_gram701_left_eq box27686_4_gram701_right_eq box27686_4_gram702_checked box27686_4_gram703_checked

def box27686_4_gram697 : Tree 12 := .split 24 0x321061a5a27321303210213032107032213032102130632032102173213032102173a0725471a3714371703121303210 1 10 (133852244287610) box27686_4_gram698 box27686_4_gram701
private theorem box27686_4_gram697_checked : box27686_4_gram697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram681_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram697_run box27686_4_gram697_left_eq box27686_4_gram697_right_eq box27686_4_gram698_checked box27686_4_gram701_checked

def box27686_4_gram681 : Tree 12 := .split 7 0x2130321021732130321021733270 1 7 (-39373272796631) box27686_4_gram682 box27686_4_gram697
theorem box27686_4_gram681_checked : box27686_4_gram681.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram667_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram681_run box27686_4_gram681_left_eq box27686_4_gram681_right_eq box27686_4_gram682_checked box27686_4_gram697_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
