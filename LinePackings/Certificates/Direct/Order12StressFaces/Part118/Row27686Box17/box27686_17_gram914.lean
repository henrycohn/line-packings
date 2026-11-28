module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram913_left.bind (run row27686Orientation.signs 6 0x923097833270983080737031))).map Grid.toRows)
private def box27686_17_gram914_run0 : Option (Grid 12) := box27686_17_gram914_run0Rows.map Grid.ofRows
private theorem box27686_17_gram914_run0_eq : (box27686_17_gram913_left.bind (run row27686Orientation.signs 6 0x923097833270983080737031)) = box27686_17_gram914_run0 := by decide +kernel

private theorem box27686_17_gram914_run : box27686_17_gram913_left.bind (run row27686Orientation.signs 6 0x923097833270983080737031) = box27686_17_gram914_run0 :=
  box27686_17_gram914_run0_eq

private def box27686_17_gram914_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram914_run0 0 0 1 7 (-34295154944767) false).map Grid.toRows)
private def box27686_17_gram914_left : Option (Grid 12) := box27686_17_gram914_leftRows.map Grid.ofRows
private theorem box27686_17_gram914_left_eq : splitChild? row27686Orientation.signs box27686_17_gram914_run0 0 0 1 7 (-34295154944767) false = box27686_17_gram914_left := by decide +kernel

private def box27686_17_gram914_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram914_run0 0 0 1 7 (-34295154944767) true).map Grid.toRows)
private def box27686_17_gram914_right : Option (Grid 12) := box27686_17_gram914_rightRows.map Grid.ofRows
private theorem box27686_17_gram914_right_eq : splitChild? row27686Orientation.signs box27686_17_gram914_run0 0 0 1 7 (-34295154944767) true = box27686_17_gram914_right := by decide +kernel

private def box27686_17_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram914_left.bind (run row27686Orientation.signs 32 0x90b88073b07287a1b781b281708182718731903180319840b297b197917481939783918382738173807387a1b7814081847197318731903192a08490a980b198b19791748193978391838173807387a1b781a081973187319031b1809840b098b18491748193b78397839183b08381738073984387a1408184718731b398917481939783817387a187319840917481939783817387a19174849381939783a2739843914387a184a14371403184a084903270983084a743a7917481732173a0738073a07287a1a471a3717031))).map Grid.toRows)
private def box27686_17_gram915_run0 : Option (Grid 12) := box27686_17_gram915_run0Rows.map Grid.ofRows
private theorem box27686_17_gram915_run0_eq : (box27686_17_gram914_left.bind (run row27686Orientation.signs 32 0x90b88073b07287a1b781b281708182718731903180319840b297b197917481939783918382738173807387a1b7814081847197318731903192a08490a980b198b19791748193978391838173807387a1b781a081973187319031b1809840b098b18491748193b78397839183b08381738073984387a1408184718731b398917481939783817387a187319840917481939783817387a19174849381939783a2739843914387a184a14371403184a084903270983084a743a7917481732173a0738073a07287a1a471a3717031)) = box27686_17_gram915_run0 := by decide +kernel

private def box27686_17_gram915_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram915_run0.bind (run row27686Orientation.signs 32 0x90b88073b07287a1b781b281708182718731903180319840b297b197917481939783918382738173807387a1b7814081847197318731903192a08490a980b198b19791748193978391838173807387a1b781a081973187319031b1809840b098b18491748193b78397839183b08381738073984387a1408184718731b398917481939783817387a187319840))).map Grid.toRows)
private def box27686_17_gram915_run32 : Option (Grid 12) := box27686_17_gram915_run32Rows.map Grid.ofRows
private theorem box27686_17_gram915_run32_eq : (box27686_17_gram915_run0.bind (run row27686Orientation.signs 32 0x90b88073b07287a1b781b281708182718731903180319840b297b197917481939783918382738173807387a1b7814081847197318731903192a08490a980b198b19791748193978391838173807387a1b781a081973187319031b1809840b098b18491748193b78397839183b08381738073984387a1408184718731b398917481939783817387a187319840)) = box27686_17_gram915_run32 := by decide +kernel

private def box27686_17_gram915_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram915_run32.bind (run row27686Orientation.signs 32 0x90b88073b07287a1b781b281708182718731903180319840b297b197917481939783918382738173807387a1b7814081847197318731903192a08490a980b198b19791748193978391838173))).map Grid.toRows)
private def box27686_17_gram915_run64 : Option (Grid 12) := box27686_17_gram915_run64Rows.map Grid.ofRows
private theorem box27686_17_gram915_run64_eq : (box27686_17_gram915_run32.bind (run row27686Orientation.signs 32 0x90b88073b07287a1b781b281708182718731903180319840b297b197917481939783918382738173807387a1b7814081847197318731903192a08490a980b198b19791748193978391838173)) = box27686_17_gram915_run64 := by decide +kernel

private def box27686_17_gram915_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram915_run64.bind (run row27686Orientation.signs 6 0x90b88073b07287a1b781b281))).map Grid.toRows)
private def box27686_17_gram915_run96 : Option (Grid 12) := box27686_17_gram915_run96Rows.map Grid.ofRows
private theorem box27686_17_gram915_run96_eq : (box27686_17_gram915_run64.bind (run row27686Orientation.signs 6 0x90b88073b07287a1b781b281)) = box27686_17_gram915_run96 := by decide +kernel

private theorem box27686_17_gram915_run : box27686_17_gram914_left.bind (run row27686Orientation.signs 102 0x90b88073b07287a1b781b281708182718731903180319840b297b197917481939783918382738173807387a1b7814081847197318731903192a08490a980b198b19791748193978391838173807387a1b781a081973187319031b1809840b098b18491748193b78397839183b08381738073984387a1408184718731b398917481939783817387a187319840917481939783817387a19174849381939783a2739843914387a184a14371403184a084903270983084a743a7917481732173a0738073a07287a1a471a3717031) = box27686_17_gram915_run96 :=
  run_from_eq row27686Orientation.signs 32 70 0x90b88073b07287a1b781b281708182718731903180319840b297b197917481939783918382738173807387a1b7814081847197318731903192a08490a980b198b19791748193978391838173807387a1b781a081973187319031b1809840b098b18491748193b78397839183b08381738073984387a1408184718731b398917481939783817387a187319840917481939783817387a19174849381939783a2739843914387a184a14371403184a084903270983084a743a7917481732173a0738073a07287a1a471a3717031 box27686_17_gram915_run0_eq (run_from_eq row27686Orientation.signs 32 38 0x90b88073b07287a1b781b281708182718731903180319840b297b197917481939783918382738173807387a1b7814081847197318731903192a08490a980b198b19791748193978391838173807387a1b781a081973187319031b1809840b098b18491748193b78397839183b08381738073984387a1408184718731b398917481939783817387a187319840 box27686_17_gram915_run32_eq (run_from_eq row27686Orientation.signs 32 6 0x90b88073b07287a1b781b281708182718731903180319840b297b197917481939783918382738173807387a1b7814081847197318731903192a08490a980b198b19791748193978391838173 box27686_17_gram915_run64_eq (box27686_17_gram915_run96_eq)))

def box27686_17_gram915 : Tree 12 := .close 102 0x90b88073b07287a1b781b281708182718731903180319840b297b197917481939783918382738173807387a1b7814081847197318731903192a08490a980b198b19791748193978391838173807387a1b781a081973187319031b1809840b098b18491748193b78397839183b08381738073984387a1408184718731b398917481939783817387a187319840917481939783817387a19174849381939783a2739843914387a184a14371403184a084903270983084a743a7917481732173a0738073a07287a1a471a3717031
private theorem box27686_17_gram915_checked : box27686_17_gram915.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram914_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram915_run (by decide +kernel)

private def box27686_17_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram914_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_17_gram916_run0 : Option (Grid 12) := box27686_17_gram916_run0Rows.map Grid.ofRows
private theorem box27686_17_gram916_run0_eq : (box27686_17_gram914_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_17_gram916_run0 := by decide +kernel

private theorem box27686_17_gram916_run : box27686_17_gram914_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_17_gram916_run0 :=
  box27686_17_gram916_run0_eq

private def box27686_17_gram916_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram916_run0 0 0 1 10 (80379861973070) false).map Grid.toRows)
private def box27686_17_gram916_left : Option (Grid 12) := box27686_17_gram916_leftRows.map Grid.ofRows
private theorem box27686_17_gram916_left_eq : splitChild? row27686Orientation.signs box27686_17_gram916_run0 0 0 1 10 (80379861973070) false = box27686_17_gram916_left := by decide +kernel

private def box27686_17_gram916_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram916_run0 0 0 1 10 (80379861973070) true).map Grid.toRows)
private def box27686_17_gram916_right : Option (Grid 12) := box27686_17_gram916_rightRows.map Grid.ofRows
private theorem box27686_17_gram916_right_eq : splitChild? row27686Orientation.signs box27686_17_gram916_run0 0 0 1 10 (80379861973070) true = box27686_17_gram916_right := by decide +kernel

private def box27686_17_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram916_left.bind (run row27686Orientation.signs 4 0x76536320607275a1))).map Grid.toRows)
private def box27686_17_gram917_run0 : Option (Grid 12) := box27686_17_gram917_run0Rows.map Grid.ofRows
private theorem box27686_17_gram917_run0_eq : (box27686_17_gram916_left.bind (run row27686Orientation.signs 4 0x76536320607275a1)) = box27686_17_gram917_run0 := by decide +kernel

private theorem box27686_17_gram917_run : box27686_17_gram916_left.bind (run row27686Orientation.signs 4 0x76536320607275a1) = box27686_17_gram917_run0 :=
  box27686_17_gram917_run0_eq

private def box27686_17_gram917_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram917_run0 0 0 3 7 (93842460516065) false).map Grid.toRows)
private def box27686_17_gram917_left : Option (Grid 12) := box27686_17_gram917_leftRows.map Grid.ofRows
private theorem box27686_17_gram917_left_eq : splitChild? row27686Orientation.signs box27686_17_gram917_run0 0 0 3 7 (93842460516065) false = box27686_17_gram917_left := by decide +kernel

private def box27686_17_gram917_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram917_run0 0 0 3 7 (93842460516065) true).map Grid.toRows)
private def box27686_17_gram917_right : Option (Grid 12) := box27686_17_gram917_rightRows.map Grid.ofRows
private theorem box27686_17_gram917_right_eq : splitChild? row27686Orientation.signs box27686_17_gram917_run0 0 0 3 7 (93842460516065) true = box27686_17_gram917_right := by decide +kernel

private def box27686_17_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram917_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686736352763296716371762196b863a85286a6856175978385738273917387a185a1a6718671762198306175978385738173807387a17621983061a5817321738073a6537653635287a13270632052736072a371537170313270))).map Grid.toRows)
private def box27686_17_gram918_run0 : Option (Grid 12) := box27686_17_gram918_run0Rows.map Grid.ofRows
private theorem box27686_17_gram918_run0_eq : (box27686_17_gram917_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686736352763296716371762196b863a85286a6856175978385738273917387a185a1a6718671762198306175978385738173807387a17621983061a5817321738073a6537653635287a13270632052736072a371537170313270)) = box27686_17_gram918_run0 := by decide +kernel

private def box27686_17_gram918_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram918_run0.bind (run row27686Orientation.signs 17 0x63b996b8b39898b686736352763296716371762196b863a85286a685617597838573))).map Grid.toRows)
private def box27686_17_gram918_run32 : Option (Grid 12) := box27686_17_gram918_run32Rows.map Grid.ofRows
private theorem box27686_17_gram918_run32_eq : (box27686_17_gram918_run0.bind (run row27686Orientation.signs 17 0x63b996b8b39898b686736352763296716371762196b863a85286a685617597838573)) = box27686_17_gram918_run32 := by decide +kernel

private theorem box27686_17_gram918_run : box27686_17_gram917_left.bind (run row27686Orientation.signs 49 0x63b996b8b39898b686736352763296716371762196b863a85286a6856175978385738273917387a185a1a6718671762198306175978385738173807387a17621983061a5817321738073a6537653635287a13270632052736072a371537170313270) = box27686_17_gram918_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x63b996b8b39898b686736352763296716371762196b863a85286a6856175978385738273917387a185a1a6718671762198306175978385738173807387a17621983061a5817321738073a6537653635287a13270632052736072a371537170313270 box27686_17_gram918_run0_eq (box27686_17_gram918_run32_eq)

def box27686_17_gram918 : Tree 12 := .close 49 0x63b996b8b39898b686736352763296716371762196b863a85286a6856175978385738273917387a185a1a6718671762198306175978385738173807387a17621983061a5817321738073a6537653635287a13270632052736072a371537170313270
private theorem box27686_17_gram918_checked : box27686_17_gram918.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram917_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram918_run (by decide +kernel)

private def box27686_17_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram917_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671867163717621983096b861759783807387a186717621983061758173807387a176216175762161a5a6537653635252732173637032706320765391436072a371537143717031))).map Grid.toRows)
private def box27686_17_gram919_run0 : Option (Grid 12) := box27686_17_gram919_run0Rows.map Grid.ofRows
private theorem box27686_17_gram919_run0_eq : (box27686_17_gram917_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671867163717621983096b861759783807387a186717621983061758173807387a176216175762161a5a6537653635252732173637032706320765391436072a371537143717031)) = box27686_17_gram919_run0 := by decide +kernel

private def box27686_17_gram919_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram919_run0.bind (run row27686Orientation.signs 8 0x63b996b8b39898b69671867163717621))).map Grid.toRows)
private def box27686_17_gram919_run32 : Option (Grid 12) := box27686_17_gram919_run32Rows.map Grid.ofRows
private theorem box27686_17_gram919_run32_eq : (box27686_17_gram919_run0.bind (run row27686Orientation.signs 8 0x63b996b8b39898b69671867163717621)) = box27686_17_gram919_run32 := by decide +kernel

private theorem box27686_17_gram919_run : box27686_17_gram917_right.bind (run row27686Orientation.signs 40 0x63b996b8b39898b69671867163717621983096b861759783807387a186717621983061758173807387a176216175762161a5a6537653635252732173637032706320765391436072a371537143717031) = box27686_17_gram919_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x63b996b8b39898b69671867163717621983096b861759783807387a186717621983061758173807387a176216175762161a5a6537653635252732173637032706320765391436072a371537143717031 box27686_17_gram919_run0_eq (box27686_17_gram919_run32_eq)

def box27686_17_gram919 : Tree 12 := .close 40 0x63b996b8b39898b69671867163717621983096b861759783807387a186717621983061758173807387a176216175762161a5a6537653635252732173637032706320765391436072a371537143717031
private theorem box27686_17_gram919_checked : box27686_17_gram919.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram917_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram919_run (by decide +kernel)

def box27686_17_gram917 : Tree 12 := .split 4 0x76536320607275a1 3 7 (93842460516065) box27686_17_gram918 box27686_17_gram919
private theorem box27686_17_gram917_checked : box27686_17_gram917.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram916_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram917_run box27686_17_gram917_left_eq box27686_17_gram917_right_eq box27686_17_gram918_checked box27686_17_gram919_checked

private def box27686_17_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram916_right.bind (run row27686Orientation.signs 4 0x76536320607275a1))).map Grid.toRows)
private def box27686_17_gram920_run0 : Option (Grid 12) := box27686_17_gram920_run0Rows.map Grid.ofRows
private theorem box27686_17_gram920_run0_eq : (box27686_17_gram916_right.bind (run row27686Orientation.signs 4 0x76536320607275a1)) = box27686_17_gram920_run0 := by decide +kernel

private theorem box27686_17_gram920_run : box27686_17_gram916_right.bind (run row27686Orientation.signs 4 0x76536320607275a1) = box27686_17_gram920_run0 :=
  box27686_17_gram920_run0_eq

private def box27686_17_gram920_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram920_run0 0 0 3 7 (93842460516065) false).map Grid.toRows)
private def box27686_17_gram920_left : Option (Grid 12) := box27686_17_gram920_leftRows.map Grid.ofRows
private theorem box27686_17_gram920_left_eq : splitChild? row27686Orientation.signs box27686_17_gram920_run0 0 0 3 7 (93842460516065) false = box27686_17_gram920_left := by decide +kernel

private def box27686_17_gram920_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram920_run0 0 0 3 7 (93842460516065) true).map Grid.toRows)
private def box27686_17_gram920_right : Option (Grid 12) := box27686_17_gram920_rightRows.map Grid.ofRows
private theorem box27686_17_gram920_right_eq : splitChild? row27686Orientation.signs box27686_17_gram920_run0 0 0 3 7 (93842460516065) true = box27686_17_gram920_right := by decide +kernel

private def box27686_17_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram920_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621983096b886756175978385738173807387a186717621983061a5817321738073a6537653635287a13270632052736072a37153717031))).map Grid.toRows)
private def box27686_17_gram921_run0 : Option (Grid 12) := box27686_17_gram921_run0Rows.map Grid.ofRows
private theorem box27686_17_gram921_run0_eq : (box27686_17_gram920_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621983096b886756175978385738173807387a186717621983061a5817321738073a6537653635287a13270632052736072a37153717031)) = box27686_17_gram921_run0 := by decide +kernel

private def box27686_17_gram921_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram921_run0.bind (run row27686Orientation.signs 1 0x86b9))).map Grid.toRows)
private def box27686_17_gram921_run32 : Option (Grid 12) := box27686_17_gram921_run32Rows.map Grid.ofRows
private theorem box27686_17_gram921_run32_eq : (box27686_17_gram921_run0.bind (run row27686Orientation.signs 1 0x86b9)) = box27686_17_gram921_run32 := by decide +kernel

private theorem box27686_17_gram921_run : box27686_17_gram920_left.bind (run row27686Orientation.signs 33 0x86b996b898b6967186717621983096b886756175978385738173807387a186717621983061a5817321738073a6537653635287a13270632052736072a37153717031) = box27686_17_gram921_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x86b996b898b6967186717621983096b886756175978385738173807387a186717621983061a5817321738073a6537653635287a13270632052736072a37153717031 box27686_17_gram921_run0_eq (box27686_17_gram921_run32_eq)

def box27686_17_gram921 : Tree 12 := .close 33 0x86b996b898b6967186717621983096b886756175978385738173807387a186717621983061a5817321738073a6537653635287a13270632052736072a37153717031
private theorem box27686_17_gram921_checked : box27686_17_gram921.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram920_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram921_run (by decide +kernel)

private def box27686_17_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram920_right.bind (run row27686Orientation.signs 14 0x61a58073a6537653635287a163205273217360723270a37153717031))).map Grid.toRows)
private def box27686_17_gram922_run0 : Option (Grid 12) := box27686_17_gram922_run0Rows.map Grid.ofRows
private theorem box27686_17_gram922_run0_eq : (box27686_17_gram920_right.bind (run row27686Orientation.signs 14 0x61a58073a6537653635287a163205273217360723270a37153717031)) = box27686_17_gram922_run0 := by decide +kernel

private theorem box27686_17_gram922_run : box27686_17_gram920_right.bind (run row27686Orientation.signs 14 0x61a58073a6537653635287a163205273217360723270a37153717031) = box27686_17_gram922_run0 :=
  box27686_17_gram922_run0_eq

private def box27686_17_gram922_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram922_run0 0 0 1 7 (-28534566566229) false).map Grid.toRows)
private def box27686_17_gram922_left : Option (Grid 12) := box27686_17_gram922_leftRows.map Grid.ofRows
private theorem box27686_17_gram922_left_eq : splitChild? row27686Orientation.signs box27686_17_gram922_run0 0 0 1 7 (-28534566566229) false = box27686_17_gram922_left := by decide +kernel

private def box27686_17_gram922_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram922_run0 0 0 1 7 (-28534566566229) true).map Grid.toRows)
private def box27686_17_gram922_right : Option (Grid 12) := box27686_17_gram922_rightRows.map Grid.ofRows
private theorem box27686_17_gram922_right_eq : splitChild? row27686Orientation.signs box27686_17_gram922_run0 0 0 1 7 (-28534566566229) true = box27686_17_gram922_right := by decide +kernel

private def box27686_17_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram922_left.bind (run row27686Orientation.signs 32 0x86b996b898b696758675978385739753984387a18671537143719541762184a021a0983043a761a5917497838173a0738073a6539143a072635275a184a1a4715471a37153714371a2717031))).map Grid.toRows)
private def box27686_17_gram923_run0 : Option (Grid 12) := box27686_17_gram923_run0Rows.map Grid.ofRows
private theorem box27686_17_gram923_run0_eq : (box27686_17_gram922_left.bind (run row27686Orientation.signs 32 0x86b996b898b696758675978385739753984387a18671537143719541762184a021a0983043a761a5917497838173a0738073a6539143a072635275a184a1a4715471a37153714371a2717031)) = box27686_17_gram923_run0 := by decide +kernel

private def box27686_17_gram923_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram923_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6967586759783))).map Grid.toRows)
private def box27686_17_gram923_run32 : Option (Grid 12) := box27686_17_gram923_run32Rows.map Grid.ofRows
private theorem box27686_17_gram923_run32_eq : (box27686_17_gram923_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6967586759783)) = box27686_17_gram923_run32 := by decide +kernel

private theorem box27686_17_gram923_run : box27686_17_gram922_left.bind (run row27686Orientation.signs 38 0x86b996b898b696758675978385739753984387a18671537143719541762184a021a0983043a761a5917497838173a0738073a6539143a072635275a184a1a4715471a37153714371a2717031) = box27686_17_gram923_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x86b996b898b696758675978385739753984387a18671537143719541762184a021a0983043a761a5917497838173a0738073a6539143a072635275a184a1a4715471a37153714371a2717031 box27686_17_gram923_run0_eq (box27686_17_gram923_run32_eq)

def box27686_17_gram923 : Tree 12 := .close 38 0x86b996b898b696758675978385739753984387a18671537143719541762184a021a0983043a761a5917497838173a0738073a6539143a072635275a184a1a4715471a37153714371a2717031
private theorem box27686_17_gram923_checked : box27686_17_gram923.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram922_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram923_run (by decide +kernel)

private def box27686_17_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram922_right.bind (run row27686Orientation.signs 31 0x819798b696759783817387a186719541762121a096b88675617587a3857381732173a0739143a07287a175a186715471a37153714371a271703176219830))).map Grid.toRows)
private def box27686_17_gram924_run0 : Option (Grid 12) := box27686_17_gram924_run0Rows.map Grid.ofRows
private theorem box27686_17_gram924_run0_eq : (box27686_17_gram922_right.bind (run row27686Orientation.signs 31 0x819798b696759783817387a186719541762121a096b88675617587a3857381732173a0739143a07287a175a186715471a37153714371a271703176219830)) = box27686_17_gram924_run0 := by decide +kernel

private theorem box27686_17_gram924_run : box27686_17_gram922_right.bind (run row27686Orientation.signs 31 0x819798b696759783817387a186719541762121a096b88675617587a3857381732173a0739143a07287a175a186715471a37153714371a271703176219830) = box27686_17_gram924_run0 :=
  box27686_17_gram924_run0_eq

def box27686_17_gram924 : Tree 12 := .close 31 0x819798b696759783817387a186719541762121a096b88675617587a3857381732173a0739143a07287a175a186715471a37153714371a271703176219830
private theorem box27686_17_gram924_checked : box27686_17_gram924.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram922_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram924_run (by decide +kernel)

def box27686_17_gram922 : Tree 12 := .split 14 0x61a58073a6537653635287a163205273217360723270a37153717031 1 7 (-28534566566229) box27686_17_gram923 box27686_17_gram924
private theorem box27686_17_gram922_checked : box27686_17_gram922.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram920_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram922_run box27686_17_gram922_left_eq box27686_17_gram922_right_eq box27686_17_gram923_checked box27686_17_gram924_checked

def box27686_17_gram920 : Tree 12 := .split 4 0x76536320607275a1 3 7 (93842460516065) box27686_17_gram921 box27686_17_gram922
private theorem box27686_17_gram920_checked : box27686_17_gram920.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram916_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram920_run box27686_17_gram920_left_eq box27686_17_gram920_right_eq box27686_17_gram921_checked box27686_17_gram922_checked

def box27686_17_gram916 : Tree 12 := .split 2 0x32707031 1 10 (80379861973070) box27686_17_gram917 box27686_17_gram920
private theorem box27686_17_gram916_checked : box27686_17_gram916.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram914_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram916_run box27686_17_gram916_left_eq box27686_17_gram916_right_eq box27686_17_gram917_checked box27686_17_gram920_checked

def box27686_17_gram914 : Tree 12 := .split 6 0x923097833270983080737031 1 7 (-34295154944767) box27686_17_gram915 box27686_17_gram916
theorem box27686_17_gram914_checked : box27686_17_gram914.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram913_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram914_run box27686_17_gram914_left_eq box27686_17_gram914_right_eq box27686_17_gram915_checked box27686_17_gram916_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
