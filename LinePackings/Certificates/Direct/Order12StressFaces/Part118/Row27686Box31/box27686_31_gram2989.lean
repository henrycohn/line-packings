module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram2989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2981_right.bind (run row27686Orientation.signs 8 0x50736372327043a775a1a471a3717031))).map Grid.toRows)
private def box27686_31_gram2989_run0 : Option (Grid 12) := box27686_31_gram2989_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2989_run0_eq : (box27686_31_gram2981_right.bind (run row27686Orientation.signs 8 0x50736372327043a775a1a471a3717031)) = box27686_31_gram2989_run0 := by decide +kernel

private theorem box27686_31_gram2989_run : box27686_31_gram2981_right.bind (run row27686Orientation.signs 8 0x50736372327043a775a1a471a3717031) = box27686_31_gram2989_run0 :=
  box27686_31_gram2989_run0_eq

private def box27686_31_gram2989_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2989_run0 0 0 3 7 (63243988010995) false).map Grid.toRows)
private def box27686_31_gram2989_left : Option (Grid 12) := box27686_31_gram2989_leftRows.map Grid.ofRows
private theorem box27686_31_gram2989_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2989_run0 0 0 3 7 (63243988010995) false = box27686_31_gram2989_left := by decide +kernel

private def box27686_31_gram2989_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2989_run0 0 0 3 7 (63243988010995) true).map Grid.toRows)
private def box27686_31_gram2989_right : Option (Grid 12) := box27686_31_gram2989_rightRows.map Grid.ofRows
private theorem box27686_31_gram2989_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2989_run0 0 0 3 7 (63243988010995) true = box27686_31_gram2989_right := by decide +kernel

private def box27686_31_gram2990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2989_left.bind (run row27686Orientation.signs 30 0x32a06175a2732173762132a06175a2732173762132a0a94061a5a273a65376536352a05150314031327087a352732173a072a3715371437170313270))).map Grid.toRows)
private def box27686_31_gram2990_run0 : Option (Grid 12) := box27686_31_gram2990_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2990_run0_eq : (box27686_31_gram2989_left.bind (run row27686Orientation.signs 30 0x32a06175a2732173762132a06175a2732173762132a0a94061a5a273a65376536352a05150314031327087a352732173a072a3715371437170313270)) = box27686_31_gram2990_run0 := by decide +kernel

private theorem box27686_31_gram2990_run : box27686_31_gram2989_left.bind (run row27686Orientation.signs 30 0x32a06175a2732173762132a06175a2732173762132a0a94061a5a273a65376536352a05150314031327087a352732173a072a3715371437170313270) = box27686_31_gram2990_run0 :=
  box27686_31_gram2990_run0_eq

private def box27686_31_gram2990_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2990_run0 0 0 1 10 (148073848626440) false).map Grid.toRows)
private def box27686_31_gram2990_left : Option (Grid 12) := box27686_31_gram2990_leftRows.map Grid.ofRows
private theorem box27686_31_gram2990_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2990_run0 0 0 1 10 (148073848626440) false = box27686_31_gram2990_left := by decide +kernel

private def box27686_31_gram2990_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2990_run0 0 0 1 10 (148073848626440) true).map Grid.toRows)
private def box27686_31_gram2990_right : Option (Grid 12) := box27686_31_gram2990_rightRows.map Grid.ofRows
private theorem box27686_31_gram2990_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2990_run0 0 0 1 10 (148073848626440) true = box27686_31_gram2990_right := by decide +kernel

private def box27686_31_gram2991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2990_left.bind (run row27686Orientation.signs 19 0x92a032a0a94061a582a1a0515031a621914387a1537143a761a5817387a175a1a471a371a621))).map Grid.toRows)
private def box27686_31_gram2991_run0 : Option (Grid 12) := box27686_31_gram2991_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2991_run0_eq : (box27686_31_gram2990_left.bind (run row27686Orientation.signs 19 0x92a032a0a94061a582a1a0515031a621914387a1537143a761a5817387a175a1a471a371a621)) = box27686_31_gram2991_run0 := by decide +kernel

private theorem box27686_31_gram2991_run : box27686_31_gram2990_left.bind (run row27686Orientation.signs 19 0x92a032a0a94061a582a1a0515031a621914387a1537143a761a5817387a175a1a471a371a621) = box27686_31_gram2991_run0 :=
  box27686_31_gram2991_run0_eq

private def box27686_31_gram2991_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2991_run0 0 0 1 7 (-57611850238481) false).map Grid.toRows)
private def box27686_31_gram2991_left : Option (Grid 12) := box27686_31_gram2991_leftRows.map Grid.ofRows
private theorem box27686_31_gram2991_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2991_run0 0 0 1 7 (-57611850238481) false = box27686_31_gram2991_left := by decide +kernel

private def box27686_31_gram2991_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2991_run0 0 0 1 7 (-57611850238481) true).map Grid.toRows)
private def box27686_31_gram2991_right : Option (Grid 12) := box27686_31_gram2991_rightRows.map Grid.ofRows
private theorem box27686_31_gram2991_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2991_run0 0 0 1 7 (-57611850238481) true = box27686_31_gram2991_right := by decide +kernel

private def box27686_31_gram2992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2991_left.bind (run row27686Orientation.signs 32 0x862186b982b996b8b2a898b6b29661a592a381939873827321739143ba92967197419731a6218621762192a082a032a0a940984084a743a781a7b296617587a380a3a2732173a07391439043a07275a19671a471a3714371973170317621))).map Grid.toRows)
private def box27686_31_gram2992_run0 : Option (Grid 12) := box27686_31_gram2992_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2992_run0_eq : (box27686_31_gram2991_left.bind (run row27686Orientation.signs 32 0x862186b982b996b8b2a898b6b29661a592a381939873827321739143ba92967197419731a6218621762192a082a032a0a940984084a743a781a7b296617587a380a3a2732173a07391439043a07275a19671a471a3714371973170317621)) = box27686_31_gram2992_run0 := by decide +kernel

private def box27686_31_gram2992_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2992_run0.bind (run row27686Orientation.signs 15 0x862186b982b996b8b2a898b6b29661a592a381939873827321739143ba92))).map Grid.toRows)
private def box27686_31_gram2992_run32 : Option (Grid 12) := box27686_31_gram2992_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2992_run32_eq : (box27686_31_gram2992_run0.bind (run row27686Orientation.signs 15 0x862186b982b996b8b2a898b6b29661a592a381939873827321739143ba92)) = box27686_31_gram2992_run32 := by decide +kernel

private theorem box27686_31_gram2992_run : box27686_31_gram2991_left.bind (run row27686Orientation.signs 47 0x862186b982b996b8b2a898b6b29661a592a381939873827321739143ba92967197419731a6218621762192a082a032a0a940984084a743a781a7b296617587a380a3a2732173a07391439043a07275a19671a471a3714371973170317621) = box27686_31_gram2992_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x862186b982b996b8b2a898b6b29661a592a381939873827321739143ba92967197419731a6218621762192a082a032a0a940984084a743a781a7b296617587a380a3a2732173a07391439043a07275a19671a471a3714371973170317621 box27686_31_gram2992_run0_eq (box27686_31_gram2992_run32_eq)

def box27686_31_gram2992 : Tree 12 := .close 47 0x862186b982b996b8b2a898b6b29661a592a381939873827321739143ba92967197419731a6218621762192a082a032a0a940984084a743a781a7b296617587a380a3a2732173a07391439043a07275a19671a471a3714371973170317621
private theorem box27686_31_gram2992_checked : box27686_31_gram2992.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2991_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2992_run (by decide +kernel)

private def box27686_31_gram2993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2991_right.bind (run row27686Orientation.signs 32 0x81b661a5b193b3a2ba92b162a621862192a032a0a940b2a821a7b296617590a3a273827381732173ba9282a19671a051973150314031762192a032a0a94021a7b296617587a390a3a27321739143a07287a175a19671a471a37153714371973170317621))).map Grid.toRows)
private def box27686_31_gram2993_run0 : Option (Grid 12) := box27686_31_gram2993_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2993_run0_eq : (box27686_31_gram2991_right.bind (run row27686Orientation.signs 32 0x81b661a5b193b3a2ba92b162a621862192a032a0a940b2a821a7b296617590a3a273827381732173ba9282a19671a051973150314031762192a032a0a94021a7b296617587a390a3a27321739143a07287a175a19671a471a37153714371973170317621)) = box27686_31_gram2993_run0 := by decide +kernel

private def box27686_31_gram2993_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2993_run0.bind (run row27686Orientation.signs 18 0x81b661a5b193b3a2ba92b162a621862192a032a0a940b2a821a7b296617590a3a2738273))).map Grid.toRows)
private def box27686_31_gram2993_run32 : Option (Grid 12) := box27686_31_gram2993_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2993_run32_eq : (box27686_31_gram2993_run0.bind (run row27686Orientation.signs 18 0x81b661a5b193b3a2ba92b162a621862192a032a0a940b2a821a7b296617590a3a2738273)) = box27686_31_gram2993_run32 := by decide +kernel

private theorem box27686_31_gram2993_run : box27686_31_gram2991_right.bind (run row27686Orientation.signs 50 0x81b661a5b193b3a2ba92b162a621862192a032a0a940b2a821a7b296617590a3a273827381732173ba9282a19671a051973150314031762192a032a0a94021a7b296617587a390a3a27321739143a07287a175a19671a471a37153714371973170317621) = box27686_31_gram2993_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x81b661a5b193b3a2ba92b162a621862192a032a0a940b2a821a7b296617590a3a273827381732173ba9282a19671a051973150314031762192a032a0a94021a7b296617587a390a3a27321739143a07287a175a19671a471a37153714371973170317621 box27686_31_gram2993_run0_eq (box27686_31_gram2993_run32_eq)

def box27686_31_gram2993 : Tree 12 := .close 50 0x81b661a5b193b3a2ba92b162a621862192a032a0a940b2a821a7b296617590a3a273827381732173ba9282a19671a051973150314031762192a032a0a94021a7b296617587a390a3a27321739143a07287a175a19671a471a37153714371973170317621
private theorem box27686_31_gram2993_checked : box27686_31_gram2993.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2991_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2993_run (by decide +kernel)

def box27686_31_gram2991 : Tree 12 := .split 19 0x92a032a0a94061a582a1a0515031a621914387a1537143a761a5817387a175a1a471a371a621 1 7 (-57611850238481) box27686_31_gram2992 box27686_31_gram2993
private theorem box27686_31_gram2991_checked : box27686_31_gram2991.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2990_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2991_run box27686_31_gram2991_left_eq box27686_31_gram2991_right_eq box27686_31_gram2992_checked box27686_31_gram2993_checked

private def box27686_31_gram2994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2990_right.bind (run row27686Orientation.signs 32 0xa165619491646493a6737632643163b996b8b39898b661a596716471a621862176216321984086b996b821a798b661a597a390a3a2738273217380739671a6218621762132a0a940984086b984a721a798b661a597a390a3a27382738173217387a19671a6218621762132a0a940984086b984a721a798b661a590a380a3a273827381732173807387a19671a05197315031a6218621762132a0a940984084a721a761a590a3a2738273817321738073914387a153714031a62132a0a94043a721a7617587a390a3a273817387a175a1a471a371a0517621))).map Grid.toRows)
private def box27686_31_gram2994_run0 : Option (Grid 12) := box27686_31_gram2994_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2994_run0_eq : (box27686_31_gram2990_right.bind (run row27686Orientation.signs 32 0xa165619491646493a6737632643163b996b8b39898b661a596716471a621862176216321984086b996b821a798b661a597a390a3a2738273217380739671a6218621762132a0a940984086b984a721a798b661a597a390a3a27382738173217387a19671a6218621762132a0a940984086b984a721a798b661a590a380a3a273827381732173807387a19671a05197315031a6218621762132a0a940984084a721a761a590a3a2738273817321738073914387a153714031a62132a0a94043a721a7617587a390a3a273817387a175a1a471a371a0517621)) = box27686_31_gram2994_run0 := by decide +kernel

private def box27686_31_gram2994_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2994_run0.bind (run row27686Orientation.signs 32 0xa165619491646493a6737632643163b996b8b39898b661a596716471a621862176216321984086b996b821a798b661a597a390a3a2738273217380739671a6218621762132a0a940984086b984a721a798b661a597a390a3a27382738173217387a19671a6218621762132a0a940984086b984a721a798b661a590a380a3a273827381732173807387a19671a05197315031a62186217621))).map Grid.toRows)
private def box27686_31_gram2994_run32 : Option (Grid 12) := box27686_31_gram2994_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2994_run32_eq : (box27686_31_gram2994_run0.bind (run row27686Orientation.signs 32 0xa165619491646493a6737632643163b996b8b39898b661a596716471a621862176216321984086b996b821a798b661a597a390a3a2738273217380739671a6218621762132a0a940984086b984a721a798b661a597a390a3a27382738173217387a19671a6218621762132a0a940984086b984a721a798b661a590a380a3a273827381732173807387a19671a05197315031a62186217621)) = box27686_31_gram2994_run32 := by decide +kernel

private def box27686_31_gram2994_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2994_run32.bind (run row27686Orientation.signs 32 0xa165619491646493a6737632643163b996b8b39898b661a596716471a621862176216321984086b996b821a798b661a597a390a3a2738273217380739671a6218621762132a0a940984086b984a721a798b661a597a390a3))).map Grid.toRows)
private def box27686_31_gram2994_run64 : Option (Grid 12) := box27686_31_gram2994_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2994_run64_eq : (box27686_31_gram2994_run32.bind (run row27686Orientation.signs 32 0xa165619491646493a6737632643163b996b8b39898b661a596716471a621862176216321984086b996b821a798b661a597a390a3a2738273217380739671a6218621762132a0a940984086b984a721a798b661a597a390a3)) = box27686_31_gram2994_run64 := by decide +kernel

private def box27686_31_gram2994_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2994_run64.bind (run row27686Orientation.signs 12 0xa165619491646493a6737632643163b996b8b39898b661a5))).map Grid.toRows)
private def box27686_31_gram2994_run96 : Option (Grid 12) := box27686_31_gram2994_run96Rows.map Grid.ofRows
private theorem box27686_31_gram2994_run96_eq : (box27686_31_gram2994_run64.bind (run row27686Orientation.signs 12 0xa165619491646493a6737632643163b996b8b39898b661a5)) = box27686_31_gram2994_run96 := by decide +kernel

private theorem box27686_31_gram2994_run : box27686_31_gram2990_right.bind (run row27686Orientation.signs 108 0xa165619491646493a6737632643163b996b8b39898b661a596716471a621862176216321984086b996b821a798b661a597a390a3a2738273217380739671a6218621762132a0a940984086b984a721a798b661a597a390a3a27382738173217387a19671a6218621762132a0a940984086b984a721a798b661a590a380a3a273827381732173807387a19671a05197315031a6218621762132a0a940984084a721a761a590a3a2738273817321738073914387a153714031a62132a0a94043a721a7617587a390a3a273817387a175a1a471a371a0517621) = box27686_31_gram2994_run96 :=
  run_from_eq row27686Orientation.signs 32 76 0xa165619491646493a6737632643163b996b8b39898b661a596716471a621862176216321984086b996b821a798b661a597a390a3a2738273217380739671a6218621762132a0a940984086b984a721a798b661a597a390a3a27382738173217387a19671a6218621762132a0a940984086b984a721a798b661a590a380a3a273827381732173807387a19671a05197315031a6218621762132a0a940984084a721a761a590a3a2738273817321738073914387a153714031a62132a0a94043a721a7617587a390a3a273817387a175a1a471a371a0517621 box27686_31_gram2994_run0_eq (run_from_eq row27686Orientation.signs 32 44 0xa165619491646493a6737632643163b996b8b39898b661a596716471a621862176216321984086b996b821a798b661a597a390a3a2738273217380739671a6218621762132a0a940984086b984a721a798b661a597a390a3a27382738173217387a19671a6218621762132a0a940984086b984a721a798b661a590a380a3a273827381732173807387a19671a05197315031a62186217621 box27686_31_gram2994_run32_eq (run_from_eq row27686Orientation.signs 32 12 0xa165619491646493a6737632643163b996b8b39898b661a596716471a621862176216321984086b996b821a798b661a597a390a3a2738273217380739671a6218621762132a0a940984086b984a721a798b661a597a390a3 box27686_31_gram2994_run64_eq (box27686_31_gram2994_run96_eq)))

def box27686_31_gram2994 : Tree 12 := .close 108 0xa165619491646493a6737632643163b996b8b39898b661a596716471a621862176216321984086b996b821a798b661a597a390a3a2738273217380739671a6218621762132a0a940984086b984a721a798b661a597a390a3a27382738173217387a19671a6218621762132a0a940984086b984a721a798b661a590a380a3a273827381732173807387a19671a05197315031a6218621762132a0a940984084a721a761a590a3a2738273817321738073914387a153714031a62132a0a94043a721a7617587a390a3a273817387a175a1a471a371a0517621
private theorem box27686_31_gram2994_checked : box27686_31_gram2994.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2990_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2994_run (by decide +kernel)

def box27686_31_gram2990 : Tree 12 := .split 30 0x32a06175a2732173762132a06175a2732173762132a0a94061a5a273a65376536352a05150314031327087a352732173a072a3715371437170313270 1 10 (148073848626440) box27686_31_gram2991 box27686_31_gram2994
private theorem box27686_31_gram2990_checked : box27686_31_gram2990.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2989_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2990_run box27686_31_gram2990_left_eq box27686_31_gram2990_right_eq box27686_31_gram2991_checked box27686_31_gram2994_checked

private def box27686_31_gram2995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2989_right.bind (run row27686Orientation.signs 9 0x61a5a653765363525273a072537143717031))).map Grid.toRows)
private def box27686_31_gram2995_run0 : Option (Grid 12) := box27686_31_gram2995_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2995_run0_eq : (box27686_31_gram2989_right.bind (run row27686Orientation.signs 9 0x61a5a653765363525273a072537143717031)) = box27686_31_gram2995_run0 := by decide +kernel

private theorem box27686_31_gram2995_run : box27686_31_gram2989_right.bind (run row27686Orientation.signs 9 0x61a5a653765363525273a072537143717031) = box27686_31_gram2995_run0 :=
  box27686_31_gram2995_run0_eq

private def box27686_31_gram2995_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2995_run0 0 0 1 10 (148073848626440) false).map Grid.toRows)
private def box27686_31_gram2995_left : Option (Grid 12) := box27686_31_gram2995_leftRows.map Grid.ofRows
private theorem box27686_31_gram2995_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2995_run0 0 0 1 10 (148073848626440) false = box27686_31_gram2995_left := by decide +kernel

private def box27686_31_gram2995_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2995_run0 0 0 1 10 (148073848626440) true).map Grid.toRows)
private def box27686_31_gram2995_right : Option (Grid 12) := box27686_31_gram2995_rightRows.map Grid.ofRows
private theorem box27686_31_gram2995_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2995_run0 0 0 1 10 (148073848626440) true = box27686_31_gram2995_right := by decide +kernel

private def box27686_31_gram2996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2995_left.bind (run row27686Orientation.signs 16 0x6175762121a7a273217332a0a273a051503132a053714031a27375a1a371a051))).map Grid.toRows)
private def box27686_31_gram2996_run0 : Option (Grid 12) := box27686_31_gram2996_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2996_run0_eq : (box27686_31_gram2995_left.bind (run row27686Orientation.signs 16 0x6175762121a7a273217332a0a273a051503132a053714031a27375a1a371a051)) = box27686_31_gram2996_run0 := by decide +kernel

private theorem box27686_31_gram2996_run : box27686_31_gram2995_left.bind (run row27686Orientation.signs 16 0x6175762121a7a273217332a0a273a051503132a053714031a27375a1a371a051) = box27686_31_gram2996_run0 :=
  box27686_31_gram2996_run0_eq

private def box27686_31_gram2996_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2996_run0 0 0 1 7 (-57611850238481) false).map Grid.toRows)
private def box27686_31_gram2996_left : Option (Grid 12) := box27686_31_gram2996_leftRows.map Grid.ofRows
private theorem box27686_31_gram2996_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2996_run0 0 0 1 7 (-57611850238481) false = box27686_31_gram2996_left := by decide +kernel

private def box27686_31_gram2996_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2996_run0 0 0 1 7 (-57611850238481) true).map Grid.toRows)
private def box27686_31_gram2996_right : Option (Grid 12) := box27686_31_gram2996_rightRows.map Grid.ofRows
private theorem box27686_31_gram2996_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2996_run0 0 0 1 7 (-57611850238481) true = box27686_31_gram2996_right := by decide +kernel

private def box27686_31_gram2997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2996_left.bind (run row27686Orientation.signs 32 0x862186b996b821a798b6617582a381939873a27382732173914382a19671974197318621762182a032a0984084a743a7617587a380a3a2732173a0739143a07275a1a471a371437170317621))).map Grid.toRows)
private def box27686_31_gram2997_run0 : Option (Grid 12) := box27686_31_gram2997_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2997_run0_eq : (box27686_31_gram2996_left.bind (run row27686Orientation.signs 32 0x862186b996b821a798b6617582a381939873a27382732173914382a19671974197318621762182a032a0984084a743a7617587a380a3a2732173a0739143a07275a1a471a371437170317621)) = box27686_31_gram2997_run0 := by decide +kernel

private def box27686_31_gram2997_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2997_run0.bind (run row27686Orientation.signs 6 0x862186b996b821a798b66175))).map Grid.toRows)
private def box27686_31_gram2997_run32 : Option (Grid 12) := box27686_31_gram2997_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2997_run32_eq : (box27686_31_gram2997_run0.bind (run row27686Orientation.signs 6 0x862186b996b821a798b66175)) = box27686_31_gram2997_run32 := by decide +kernel

private theorem box27686_31_gram2997_run : box27686_31_gram2996_left.bind (run row27686Orientation.signs 38 0x862186b996b821a798b6617582a381939873a27382732173914382a19671974197318621762182a032a0984084a743a7617587a380a3a2732173a0739143a07275a1a471a371437170317621) = box27686_31_gram2997_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x862186b996b821a798b6617582a381939873a27382732173914382a19671974197318621762182a032a0984084a743a7617587a380a3a2732173a0739143a07275a1a471a371437170317621 box27686_31_gram2997_run0_eq (box27686_31_gram2997_run32_eq)

def box27686_31_gram2997 : Tree 12 := .close 38 0x862186b996b821a798b6617582a381939873a27382732173914382a19671974197318621762182a032a0984084a743a7617587a380a3a2732173a0739143a07275a1a471a371437170317621
private theorem box27686_31_gram2997_checked : box27686_31_gram2997.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2996_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2997_run (by decide +kernel)

private def box27686_31_gram2998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2996_right.bind (run row27686Orientation.signs 32 0x862186b996b898b68193987382732173967197318621762182a032a021a0984084a782a721a7617587a380a3a27391439043a07287a175a1a471a371437170317621))).map Grid.toRows)
private def box27686_31_gram2998_run0 : Option (Grid 12) := box27686_31_gram2998_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2998_run0_eq : (box27686_31_gram2996_right.bind (run row27686Orientation.signs 32 0x862186b996b898b68193987382732173967197318621762182a032a021a0984084a782a721a7617587a380a3a27391439043a07287a175a1a471a371437170317621)) = box27686_31_gram2998_run0 := by decide +kernel

private def box27686_31_gram2998_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2998_run0.bind (run row27686Orientation.signs 1 0x8621))).map Grid.toRows)
private def box27686_31_gram2998_run32 : Option (Grid 12) := box27686_31_gram2998_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2998_run32_eq : (box27686_31_gram2998_run0.bind (run row27686Orientation.signs 1 0x8621)) = box27686_31_gram2998_run32 := by decide +kernel

private theorem box27686_31_gram2998_run : box27686_31_gram2996_right.bind (run row27686Orientation.signs 33 0x862186b996b898b68193987382732173967197318621762182a032a021a0984084a782a721a7617587a380a3a27391439043a07287a175a1a471a371437170317621) = box27686_31_gram2998_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x862186b996b898b68193987382732173967197318621762182a032a021a0984084a782a721a7617587a380a3a27391439043a07287a175a1a471a371437170317621 box27686_31_gram2998_run0_eq (box27686_31_gram2998_run32_eq)

def box27686_31_gram2998 : Tree 12 := .close 33 0x862186b996b898b68193987382732173967197318621762182a032a021a0984084a782a721a7617587a380a3a27391439043a07287a175a1a471a371437170317621
private theorem box27686_31_gram2998_checked : box27686_31_gram2998.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2996_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2998_run (by decide +kernel)

def box27686_31_gram2996 : Tree 12 := .split 16 0x6175762121a7a273217332a0a273a051503132a053714031a27375a1a371a051 1 7 (-57611850238481) box27686_31_gram2997 box27686_31_gram2998
private theorem box27686_31_gram2996_checked : box27686_31_gram2996.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2995_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2996_run box27686_31_gram2996_left_eq box27686_31_gram2996_right_eq box27686_31_gram2997_checked box27686_31_gram2998_checked

private def box27686_31_gram2999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2995_right.bind (run row27686Orientation.signs 32 0x86b998b6ba9286b998b686b998b6b29661a59671a6218621762192a09840974086b998b661a590a3a273827321739671a6218621762132a0a940984021a761a590a3a27382732173a62132a0a94084a721a761a590a3a27381732173807387a1a62132a0a94021a761a5a2738173217370a287a1a05197315031a62191435371403132a0213043a732a721a787a3a27375a1a471a371a051))).map Grid.toRows)
private def box27686_31_gram2999_run0 : Option (Grid 12) := box27686_31_gram2999_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2999_run0_eq : (box27686_31_gram2995_right.bind (run row27686Orientation.signs 32 0x86b998b6ba9286b998b686b998b6b29661a59671a6218621762192a09840974086b998b661a590a3a273827321739671a6218621762132a0a940984021a761a590a3a27382732173a62132a0a94084a721a761a590a3a27381732173807387a1a62132a0a94021a761a5a2738173217370a287a1a05197315031a62191435371403132a0213043a732a721a787a3a27375a1a471a371a051)) = box27686_31_gram2999_run0 := by decide +kernel

private def box27686_31_gram2999_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2999_run0.bind (run row27686Orientation.signs 32 0x86b998b6ba9286b998b686b998b6b29661a59671a6218621762192a09840974086b998b661a590a3a273827321739671a6218621762132a0a940984021a761a590a3a27382732173a62132a0a94084a721a761a590a3a273))).map Grid.toRows)
private def box27686_31_gram2999_run32 : Option (Grid 12) := box27686_31_gram2999_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2999_run32_eq : (box27686_31_gram2999_run0.bind (run row27686Orientation.signs 32 0x86b998b6ba9286b998b686b998b6b29661a59671a6218621762192a09840974086b998b661a590a3a273827321739671a6218621762132a0a940984021a761a590a3a27382732173a62132a0a94084a721a761a590a3a273)) = box27686_31_gram2999_run32 := by decide +kernel

private def box27686_31_gram2999_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2999_run32.bind (run row27686Orientation.signs 12 0x86b998b6ba9286b998b686b998b6b29661a59671a6218621))).map Grid.toRows)
private def box27686_31_gram2999_run64 : Option (Grid 12) := box27686_31_gram2999_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2999_run64_eq : (box27686_31_gram2999_run32.bind (run row27686Orientation.signs 12 0x86b998b6ba9286b998b686b998b6b29661a59671a6218621)) = box27686_31_gram2999_run64 := by decide +kernel

private theorem box27686_31_gram2999_run : box27686_31_gram2995_right.bind (run row27686Orientation.signs 76 0x86b998b6ba9286b998b686b998b6b29661a59671a6218621762192a09840974086b998b661a590a3a273827321739671a6218621762132a0a940984021a761a590a3a27382732173a62132a0a94084a721a761a590a3a27381732173807387a1a62132a0a94021a761a5a2738173217370a287a1a05197315031a62191435371403132a0213043a732a721a787a3a27375a1a471a371a051) = box27686_31_gram2999_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x86b998b6ba9286b998b686b998b6b29661a59671a6218621762192a09840974086b998b661a590a3a273827321739671a6218621762132a0a940984021a761a590a3a27382732173a62132a0a94084a721a761a590a3a27381732173807387a1a62132a0a94021a761a5a2738173217370a287a1a05197315031a62191435371403132a0213043a732a721a787a3a27375a1a471a371a051 box27686_31_gram2999_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x86b998b6ba9286b998b686b998b6b29661a59671a6218621762192a09840974086b998b661a590a3a273827321739671a6218621762132a0a940984021a761a590a3a27382732173a62132a0a94084a721a761a590a3a273 box27686_31_gram2999_run32_eq (box27686_31_gram2999_run64_eq))

private def box27686_31_gram2999_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2999_run64 0 0 1 7 (-57611850238481) false).map Grid.toRows)
private def box27686_31_gram2999_left : Option (Grid 12) := box27686_31_gram2999_leftRows.map Grid.ofRows
private theorem box27686_31_gram2999_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2999_run64 0 0 1 7 (-57611850238481) false = box27686_31_gram2999_left := by decide +kernel

private def box27686_31_gram2999_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2999_run64 0 0 1 7 (-57611850238481) true).map Grid.toRows)
private def box27686_31_gram2999_right : Option (Grid 12) := box27686_31_gram2999_rightRows.map Grid.ofRows
private theorem box27686_31_gram2999_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2999_run64 0 0 1 7 (-57611850238481) true = box27686_31_gram2999_right := by decide +kernel

private def box27686_31_gram3000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2999_left.bind (run row27686Orientation.signs 26 0x96b898b69873967197419731862176219840213086b984a732a761a587a3807391439043a6719671a471a3714371973170317621))).map Grid.toRows)
private def box27686_31_gram3000_run0 : Option (Grid 12) := box27686_31_gram3000_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3000_run0_eq : (box27686_31_gram2999_left.bind (run row27686Orientation.signs 26 0x96b898b69873967197419731862176219840213086b984a732a761a587a3807391439043a6719671a471a3714371973170317621)) = box27686_31_gram3000_run0 := by decide +kernel

private theorem box27686_31_gram3000_run : box27686_31_gram2999_left.bind (run row27686Orientation.signs 26 0x96b898b69873967197419731862176219840213086b984a732a761a587a3807391439043a6719671a471a3714371973170317621) = box27686_31_gram3000_run0 :=
  box27686_31_gram3000_run0_eq

def box27686_31_gram3000 : Tree 12 := .close 26 0x96b898b69873967197419731862176219840213086b984a732a761a587a3807391439043a6719671a471a3714371973170317621
private theorem box27686_31_gram3000_checked : box27686_31_gram3000.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2999_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3000_run (by decide +kernel)

private def box27686_31_gram3001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2999_right.bind (run row27686Orientation.signs 32 0x61b8b19881a798b6b17661a5b765b79487a3b193b573b792a372b162a6719671537197318621762192a032a0a94098402130321086b9b7a8b39884a732a721a798b6b296617587a390a3a273817380739143a07287a175a19671a471a3714371973170317621))).map Grid.toRows)
private def box27686_31_gram3001_run0 : Option (Grid 12) := box27686_31_gram3001_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3001_run0_eq : (box27686_31_gram2999_right.bind (run row27686Orientation.signs 32 0x61b8b19881a798b6b17661a5b765b79487a3b193b573b792a372b162a6719671537197318621762192a032a0a94098402130321086b9b7a8b39884a732a721a798b6b296617587a390a3a273817380739143a07287a175a19671a471a3714371973170317621)) = box27686_31_gram3001_run0 := by decide +kernel

private def box27686_31_gram3001_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3001_run0.bind (run row27686Orientation.signs 19 0x61b8b19881a798b6b17661a5b765b79487a3b193b573b792a372b162a6719671537197318621))).map Grid.toRows)
private def box27686_31_gram3001_run32 : Option (Grid 12) := box27686_31_gram3001_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3001_run32_eq : (box27686_31_gram3001_run0.bind (run row27686Orientation.signs 19 0x61b8b19881a798b6b17661a5b765b79487a3b193b573b792a372b162a6719671537197318621)) = box27686_31_gram3001_run32 := by decide +kernel

private theorem box27686_31_gram3001_run : box27686_31_gram2999_right.bind (run row27686Orientation.signs 51 0x61b8b19881a798b6b17661a5b765b79487a3b193b573b792a372b162a6719671537197318621762192a032a0a94098402130321086b9b7a8b39884a732a721a798b6b296617587a390a3a273817380739143a07287a175a19671a471a3714371973170317621) = box27686_31_gram3001_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x61b8b19881a798b6b17661a5b765b79487a3b193b573b792a372b162a6719671537197318621762192a032a0a94098402130321086b9b7a8b39884a732a721a798b6b296617587a390a3a273817380739143a07287a175a19671a471a3714371973170317621 box27686_31_gram3001_run0_eq (box27686_31_gram3001_run32_eq)

def box27686_31_gram3001 : Tree 12 := .close 51 0x61b8b19881a798b6b17661a5b765b79487a3b193b573b792a372b162a6719671537197318621762192a032a0a94098402130321086b9b7a8b39884a732a721a798b6b296617587a390a3a273817380739143a07287a175a19671a471a3714371973170317621
private theorem box27686_31_gram3001_checked : box27686_31_gram3001.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2999_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3001_run (by decide +kernel)

def box27686_31_gram2999 : Tree 12 := .split 76 0x86b998b6ba9286b998b686b998b6b29661a59671a6218621762192a09840974086b998b661a590a3a273827321739671a6218621762132a0a940984021a761a590a3a27382732173a62132a0a94084a721a761a590a3a27381732173807387a1a62132a0a94021a761a5a2738173217370a287a1a05197315031a62191435371403132a0213043a732a721a787a3a27375a1a471a371a051 1 7 (-57611850238481) box27686_31_gram3000 box27686_31_gram3001
private theorem box27686_31_gram2999_checked : box27686_31_gram2999.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2995_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2999_run box27686_31_gram2999_left_eq box27686_31_gram2999_right_eq box27686_31_gram3000_checked box27686_31_gram3001_checked

def box27686_31_gram2995 : Tree 12 := .split 9 0x61a5a653765363525273a072537143717031 1 10 (148073848626440) box27686_31_gram2996 box27686_31_gram2999
private theorem box27686_31_gram2995_checked : box27686_31_gram2995.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2989_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2995_run box27686_31_gram2995_left_eq box27686_31_gram2995_right_eq box27686_31_gram2996_checked box27686_31_gram2999_checked

def box27686_31_gram2989 : Tree 12 := .split 8 0x50736372327043a775a1a471a3717031 3 7 (63243988010995) box27686_31_gram2990 box27686_31_gram2995
theorem box27686_31_gram2989_checked : box27686_31_gram2989.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2981_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2989_run box27686_31_gram2989_left_eq box27686_31_gram2989_right_eq box27686_31_gram2990_checked box27686_31_gram2995_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
