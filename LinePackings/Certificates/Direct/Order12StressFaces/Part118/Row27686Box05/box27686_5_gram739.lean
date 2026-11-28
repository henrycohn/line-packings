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
private def box27686_5_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram715_right.bind (run row27686Orientation.signs 25 0xa27397402130321021306320321070329541914021303210217340312130321043a72173a4715471a3714371703121303210))).map Grid.toRows)
private def box27686_5_gram739_run0 : Option (Grid 12) := box27686_5_gram739_run0Rows.map Grid.ofRows
private theorem box27686_5_gram739_run0_eq : (box27686_5_gram715_right.bind (run row27686Orientation.signs 25 0xa27397402130321021306320321070329541914021303210217340312130321043a72173a4715471a3714371703121303210)) = box27686_5_gram739_run0 := by decide +kernel

private theorem box27686_5_gram739_run : box27686_5_gram715_right.bind (run row27686Orientation.signs 25 0xa27397402130321021306320321070329541914021303210217340312130321043a72173a4715471a3714371703121303210) = box27686_5_gram739_run0 :=
  box27686_5_gram739_run0_eq

private def box27686_5_gram739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram739_run0 0 0 1 10 (134169114948800) false).map Grid.toRows)
private def box27686_5_gram739_left : Option (Grid 12) := box27686_5_gram739_leftRows.map Grid.ofRows
private theorem box27686_5_gram739_left_eq : splitChild? row27686Orientation.signs box27686_5_gram739_run0 0 0 1 10 (134169114948800) false = box27686_5_gram739_left := by decide +kernel

private def box27686_5_gram739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram739_run0 0 0 1 10 (134169114948800) true).map Grid.toRows)
private def box27686_5_gram739_right : Option (Grid 12) := box27686_5_gram739_rightRows.map Grid.ofRows
private theorem box27686_5_gram739_right_eq : splitChild? row27686Orientation.signs box27686_5_gram739_run0 0 0 1 10 (134169114948800) true = box27686_5_gram739_right := by decide +kernel

private def box27686_5_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram739_left.bind (run row27686Orientation.signs 16 0x61a5a67161a55031a621762161a55371a62161a5a97487a375a154a1a371a621))).map Grid.toRows)
private def box27686_5_gram740_run0 : Option (Grid 12) := box27686_5_gram740_run0Rows.map Grid.ofRows
private theorem box27686_5_gram740_run0_eq : (box27686_5_gram739_left.bind (run row27686Orientation.signs 16 0x61a5a67161a55031a621762161a55371a62161a5a97487a375a154a1a371a621)) = box27686_5_gram740_run0 := by decide +kernel

private theorem box27686_5_gram740_run : box27686_5_gram739_left.bind (run row27686Orientation.signs 16 0x61a5a67161a55031a621762161a55371a62161a5a97487a375a154a1a371a621) = box27686_5_gram740_run0 :=
  box27686_5_gram740_run0_eq

private def box27686_5_gram740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram740_run0 0 0 3 7 (47725812163475) false).map Grid.toRows)
private def box27686_5_gram740_left : Option (Grid 12) := box27686_5_gram740_leftRows.map Grid.ofRows
private theorem box27686_5_gram740_left_eq : splitChild? row27686Orientation.signs box27686_5_gram740_run0 0 0 3 7 (47725812163475) false = box27686_5_gram740_left := by decide +kernel

private def box27686_5_gram740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram740_run0 0 0 3 7 (47725812163475) true).map Grid.toRows)
private def box27686_5_gram740_right : Option (Grid 12) := box27686_5_gram740_rightRows.map Grid.ofRows
private theorem box27686_5_gram740_right_eq : splitChild? row27686Orientation.signs box27686_5_gram740_run0 0 0 3 7 (47725812163475) true = box27686_5_gram740_right := by decide +kernel

private def box27686_5_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram740_left.bind (run row27686Orientation.signs 32 0x63b8b39898b686a5637585a375a38573a382873282a153718261a6217621a32196402130321064a5617587a375a3a273a38282a182718261a621762160212130321061a587a3a27382732173a67186716471a37153718761))).map Grid.toRows)
private def box27686_5_gram741_run0 : Option (Grid 12) := box27686_5_gram741_run0Rows.map Grid.ofRows
private theorem box27686_5_gram741_run0_eq : (box27686_5_gram740_left.bind (run row27686Orientation.signs 32 0x63b8b39898b686a5637585a375a38573a382873282a153718261a6217621a32196402130321064a5617587a375a3a273a38282a182718261a621762160212130321061a587a3a27382732173a67186716471a37153718761)) = box27686_5_gram741_run0 := by decide +kernel

private def box27686_5_gram741_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram741_run0.bind (run row27686Orientation.signs 12 0x63b8b39898b686a5637585a375a38573a382873282a15371))).map Grid.toRows)
private def box27686_5_gram741_run32 : Option (Grid 12) := box27686_5_gram741_run32Rows.map Grid.ofRows
private theorem box27686_5_gram741_run32_eq : (box27686_5_gram741_run0.bind (run row27686Orientation.signs 12 0x63b8b39898b686a5637585a375a38573a382873282a15371)) = box27686_5_gram741_run32 := by decide +kernel

private theorem box27686_5_gram741_run : box27686_5_gram740_left.bind (run row27686Orientation.signs 44 0x63b8b39898b686a5637585a375a38573a382873282a153718261a6217621a32196402130321064a5617587a375a3a273a38282a182718261a621762160212130321061a587a3a27382732173a67186716471a37153718761) = box27686_5_gram741_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x63b8b39898b686a5637585a375a38573a382873282a153718261a6217621a32196402130321064a5617587a375a3a273a38282a182718261a621762160212130321061a587a3a27382732173a67186716471a37153718761 box27686_5_gram741_run0_eq (box27686_5_gram741_run32_eq)

def box27686_5_gram741 : Tree 12 := .close 44 0x63b8b39898b686a5637585a375a38573a382873282a153718261a6217621a32196402130321064a5617587a375a3a273a38282a182718261a621762160212130321061a587a3a27382732173a67186716471a37153718761
private theorem box27686_5_gram741_checked : box27686_5_gram741.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram740_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram741_run (by decide +kernel)

private def box27686_5_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram740_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375957495a375a39753a38296715371826197318621a9409840914084a7617595a375a382a3a2738173975395439143a38287325371827182614031a94043a7617587a375a380a3a273a073a382703282a18261762195402130321061a5a27382735073867187614031a6212130321043a787a3a2732173a072a3717031))).map Grid.toRows)
private def box27686_5_gram742_run0 : Option (Grid 12) := box27686_5_gram742_run0Rows.map Grid.ofRows
private theorem box27686_5_gram742_run0_eq : (box27686_5_gram740_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375957495a375a39753a38296715371826197318621a9409840914084a7617595a375a382a3a2738173975395439143a38287325371827182614031a94043a7617587a375a380a3a273a073a382703282a18261762195402130321061a5a27382735073867187614031a6212130321043a787a3a2732173a072a3717031)) = box27686_5_gram742_run0 := by decide +kernel

private def box27686_5_gram742_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram742_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375957495a375a39753a38296715371826197318621a9409840914084a7617595a375a382a3a2738173975395439143a38287325371827182614031a940))).map Grid.toRows)
private def box27686_5_gram742_run32 : Option (Grid 12) := box27686_5_gram742_run32Rows.map Grid.ofRows
private theorem box27686_5_gram742_run32_eq : (box27686_5_gram742_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375957495a375a39753a38296715371826197318621a9409840914084a7617595a375a382a3a2738173975395439143a38287325371827182614031a940)) = box27686_5_gram742_run32 := by decide +kernel

private def box27686_5_gram742_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram742_run32.bind (run row27686Orientation.signs 4 0x63b996b8b39898b6))).map Grid.toRows)
private def box27686_5_gram742_run64 : Option (Grid 12) := box27686_5_gram742_run64Rows.map Grid.ofRows
private theorem box27686_5_gram742_run64_eq : (box27686_5_gram742_run32.bind (run row27686Orientation.signs 4 0x63b996b8b39898b6)) = box27686_5_gram742_run64 := by decide +kernel

private theorem box27686_5_gram742_run : box27686_5_gram740_right.bind (run row27686Orientation.signs 68 0x63b996b8b39898b696756375957495a375a39753a38296715371826197318621a9409840914084a7617595a375a382a3a2738173975395439143a38287325371827182614031a94043a7617587a375a380a3a273a073a382703282a18261762195402130321061a5a27382735073867187614031a6212130321043a787a3a2732173a072a3717031) = box27686_5_gram742_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x63b996b8b39898b696756375957495a375a39753a38296715371826197318621a9409840914084a7617595a375a382a3a2738173975395439143a38287325371827182614031a94043a7617587a375a380a3a273a073a382703282a18261762195402130321061a5a27382735073867187614031a6212130321043a787a3a2732173a072a3717031 box27686_5_gram742_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x63b996b8b39898b696756375957495a375a39753a38296715371826197318621a9409840914084a7617595a375a382a3a2738173975395439143a38287325371827182614031a940 box27686_5_gram742_run32_eq (box27686_5_gram742_run64_eq))

def box27686_5_gram742 : Tree 12 := .close 68 0x63b996b8b39898b696756375957495a375a39753a38296715371826197318621a9409840914084a7617595a375a382a3a2738173975395439143a38287325371827182614031a94043a7617587a375a380a3a273a073a382703282a18261762195402130321061a5a27382735073867187614031a6212130321043a787a3a2732173a072a3717031
private theorem box27686_5_gram742_checked : box27686_5_gram742.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram740_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram742_run (by decide +kernel)

def box27686_5_gram740 : Tree 12 := .split 16 0x61a5a67161a55031a621762161a55371a62161a5a97487a375a154a1a371a621 3 7 (47725812163475) box27686_5_gram741 box27686_5_gram742
private theorem box27686_5_gram740_checked : box27686_5_gram740.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram739_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram740_run box27686_5_gram740_left_eq box27686_5_gram740_right_eq box27686_5_gram741_checked box27686_5_gram742_checked

private def box27686_5_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram739_right.bind (run row27686Orientation.signs 21 0x647153716451602161a575a35371a621762161a575a353714031a62143a761a5a27387a175a154a1a371))).map Grid.toRows)
private def box27686_5_gram743_run0 : Option (Grid 12) := box27686_5_gram743_run0Rows.map Grid.ofRows
private theorem box27686_5_gram743_run0_eq : (box27686_5_gram739_right.bind (run row27686Orientation.signs 21 0x647153716451602161a575a35371a621762161a575a353714031a62143a761a5a27387a175a154a1a371)) = box27686_5_gram743_run0 := by decide +kernel

private theorem box27686_5_gram743_run : box27686_5_gram739_right.bind (run row27686Orientation.signs 21 0x647153716451602161a575a35371a621762161a575a353714031a62143a761a5a27387a175a154a1a371) = box27686_5_gram743_run0 :=
  box27686_5_gram743_run0_eq

private def box27686_5_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram743_run0 0 0 3 7 (47725812163475) false).map Grid.toRows)
private def box27686_5_gram743_left : Option (Grid 12) := box27686_5_gram743_leftRows.map Grid.ofRows
private theorem box27686_5_gram743_left_eq : splitChild? row27686Orientation.signs box27686_5_gram743_run0 0 0 3 7 (47725812163475) false = box27686_5_gram743_left := by decide +kernel

private def box27686_5_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram743_run0 0 0 3 7 (47725812163475) true).map Grid.toRows)
private def box27686_5_gram743_right : Option (Grid 12) := box27686_5_gram743_rightRows.map Grid.ofRows
private theorem box27686_5_gram743_right_eq : splitChild? row27686Orientation.signs box27686_5_gram743_run0 0 0 3 7 (47725812163475) true = box27686_5_gram743_right := by decide +kernel

private def box27686_5_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram743_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a3a382a37286715371826176219640213032106475617587a375a3a2738273a37271328671647153714031762160212130321043a7617587a375a3a2732173a3715371))).map Grid.toRows)
private def box27686_5_gram744_run0 : Option (Grid 12) := box27686_5_gram744_run0Rows.map Grid.ofRows
private theorem box27686_5_gram744_run0_eq : (box27686_5_gram743_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a3a382a37286715371826176219640213032106475617587a375a3a2738273a37271328671647153714031762160212130321043a7617587a375a3a2732173a3715371)) = box27686_5_gram744_run0 := by decide +kernel

private def box27686_5_gram744_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram744_run0.bind (run row27686Orientation.signs 6 0x63b8b39898b6637575a3a382))).map Grid.toRows)
private def box27686_5_gram744_run32 : Option (Grid 12) := box27686_5_gram744_run32Rows.map Grid.ofRows
private theorem box27686_5_gram744_run32_eq : (box27686_5_gram744_run0.bind (run row27686Orientation.signs 6 0x63b8b39898b6637575a3a382)) = box27686_5_gram744_run32 := by decide +kernel

private theorem box27686_5_gram744_run : box27686_5_gram743_left.bind (run row27686Orientation.signs 38 0x63b8b39898b6637575a3a382a37286715371826176219640213032106475617587a375a3a2738273a37271328671647153714031762160212130321043a7617587a375a3a2732173a3715371) = box27686_5_gram744_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x63b8b39898b6637575a3a382a37286715371826176219640213032106475617587a375a3a2738273a37271328671647153714031762160212130321043a7617587a375a3a2732173a3715371 box27686_5_gram744_run0_eq (box27686_5_gram744_run32_eq)

def box27686_5_gram744 : Tree 12 := .close 38 0x63b8b39898b6637575a3a382a37286715371826176219640213032106475617587a375a3a2738273a37271328671647153714031762160212130321043a7617587a375a3a2732173a3715371
private theorem box27686_5_gram744_checked : box27686_5_gram744.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram743_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram744_run (by decide +kernel)

private def box27686_5_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram743_right.bind (run row27686Orientation.signs 32 0xb3a6ba8686a5637585a375a3a653a382a372a632763253718261321063b8b39898b66375617575a38573a27382738173a382a3728732867153718271826186217621984096402130321084a76475617587a375a380a3a27382732173a0738073a372a072a371))).map Grid.toRows)
private def box27686_5_gram745_run0 : Option (Grid 12) := box27686_5_gram745_run0Rows.map Grid.ofRows
private theorem box27686_5_gram745_run0_eq : (box27686_5_gram743_right.bind (run row27686Orientation.signs 32 0xb3a6ba8686a5637585a375a3a653a382a372a632763253718261321063b8b39898b66375617575a38573a27382738173a382a3728732867153718271826186217621984096402130321084a76475617587a375a380a3a27382732173a0738073a372a072a371)) = box27686_5_gram745_run0 := by decide +kernel

private def box27686_5_gram745_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram745_run0.bind (run row27686Orientation.signs 19 0xb3a6ba8686a5637585a375a3a653a382a372a632763253718261321063b8b39898b663756175))).map Grid.toRows)
private def box27686_5_gram745_run32 : Option (Grid 12) := box27686_5_gram745_run32Rows.map Grid.ofRows
private theorem box27686_5_gram745_run32_eq : (box27686_5_gram745_run0.bind (run row27686Orientation.signs 19 0xb3a6ba8686a5637585a375a3a653a382a372a632763253718261321063b8b39898b663756175)) = box27686_5_gram745_run32 := by decide +kernel

private theorem box27686_5_gram745_run : box27686_5_gram743_right.bind (run row27686Orientation.signs 51 0xb3a6ba8686a5637585a375a3a653a382a372a632763253718261321063b8b39898b66375617575a38573a27382738173a382a3728732867153718271826186217621984096402130321084a76475617587a375a380a3a27382732173a0738073a372a072a371) = box27686_5_gram745_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0xb3a6ba8686a5637585a375a3a653a382a372a632763253718261321063b8b39898b66375617575a38573a27382738173a382a3728732867153718271826186217621984096402130321084a76475617587a375a380a3a27382732173a0738073a372a072a371 box27686_5_gram745_run0_eq (box27686_5_gram745_run32_eq)

def box27686_5_gram745 : Tree 12 := .close 51 0xb3a6ba8686a5637585a375a3a653a382a372a632763253718261321063b8b39898b66375617575a38573a27382738173a382a3728732867153718271826186217621984096402130321084a76475617587a375a380a3a27382732173a0738073a372a072a371
private theorem box27686_5_gram745_checked : box27686_5_gram745.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram743_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram745_run (by decide +kernel)

def box27686_5_gram743 : Tree 12 := .split 21 0x647153716451602161a575a35371a621762161a575a353714031a62143a761a5a27387a175a154a1a371 3 7 (47725812163475) box27686_5_gram744 box27686_5_gram745
private theorem box27686_5_gram743_checked : box27686_5_gram743.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram739_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram743_run box27686_5_gram743_left_eq box27686_5_gram743_right_eq box27686_5_gram744_checked box27686_5_gram745_checked

def box27686_5_gram739 : Tree 12 := .split 25 0xa27397402130321021306320321070329541914021303210217340312130321043a72173a4715471a3714371703121303210 1 10 (134169114948800) box27686_5_gram740 box27686_5_gram743
theorem box27686_5_gram739_checked : box27686_5_gram739.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram715_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram739_run box27686_5_gram739_left_eq box27686_5_gram739_right_eq box27686_5_gram740_checked box27686_5_gram743_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
