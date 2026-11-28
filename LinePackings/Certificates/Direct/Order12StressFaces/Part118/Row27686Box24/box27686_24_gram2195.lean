module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_24_gram2195_run : box27686_24_gram2177_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram2177_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram2177_right

private def box27686_24_gram2195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2177_right 0 0 1 7 (-40132149418971) false).map Grid.toRows)
private def box27686_24_gram2195_left : Option (Grid 12) := box27686_24_gram2195_leftRows.map Grid.ofRows
private theorem box27686_24_gram2195_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2177_right 0 0 1 7 (-40132149418971) false = box27686_24_gram2195_left := by decide +kernel

private def box27686_24_gram2195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2177_right 0 0 1 7 (-40132149418971) true).map Grid.toRows)
private def box27686_24_gram2195_right : Option (Grid 12) := box27686_24_gram2195_rightRows.map Grid.ofRows
private theorem box27686_24_gram2195_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2177_right 0 0 1 7 (-40132149418971) true = box27686_24_gram2195_right := by decide +kernel

private def box27686_24_gram2196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2195_left.bind (run row27686Orientation.signs 12 0x3210a27121303210213032102130a051504375a143713271))).map Grid.toRows)
private def box27686_24_gram2196_run0 : Option (Grid 12) := box27686_24_gram2196_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2196_run0_eq : (box27686_24_gram2195_left.bind (run row27686Orientation.signs 12 0x3210a27121303210213032102130a051504375a143713271)) = box27686_24_gram2196_run0 := by decide +kernel

private theorem box27686_24_gram2196_run : box27686_24_gram2195_left.bind (run row27686Orientation.signs 12 0x3210a27121303210213032102130a051504375a143713271) = box27686_24_gram2196_run0 :=
  box27686_24_gram2196_run0_eq

private def box27686_24_gram2196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2196_run0 0 0 3 7 (125655761355746) false).map Grid.toRows)
private def box27686_24_gram2196_left : Option (Grid 12) := box27686_24_gram2196_leftRows.map Grid.ofRows
private theorem box27686_24_gram2196_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2196_run0 0 0 3 7 (125655761355746) false = box27686_24_gram2196_left := by decide +kernel

private def box27686_24_gram2196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2196_run0 0 0 3 7 (125655761355746) true).map Grid.toRows)
private def box27686_24_gram2196_right : Option (Grid 12) := box27686_24_gram2196_rightRows.map Grid.ofRows
private theorem box27686_24_gram2196_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2196_run0 0 0 3 7 (125655761355746) true = box27686_24_gram2196_right := by decide +kernel

private def box27686_24_gram2197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2196_left.bind (run row27686Orientation.signs 3 0x503153717031))).map Grid.toRows)
private def box27686_24_gram2197_run0 : Option (Grid 12) := box27686_24_gram2197_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2197_run0_eq : (box27686_24_gram2196_left.bind (run row27686Orientation.signs 3 0x503153717031)) = box27686_24_gram2197_run0 := by decide +kernel

private theorem box27686_24_gram2197_run : box27686_24_gram2196_left.bind (run row27686Orientation.signs 3 0x503153717031) = box27686_24_gram2197_run0 :=
  box27686_24_gram2197_run0_eq

private def box27686_24_gram2197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2197_run0 0 0 1 10 (106133392324145) false).map Grid.toRows)
private def box27686_24_gram2197_left : Option (Grid 12) := box27686_24_gram2197_leftRows.map Grid.ofRows
private theorem box27686_24_gram2197_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2197_run0 0 0 1 10 (106133392324145) false = box27686_24_gram2197_left := by decide +kernel

private def box27686_24_gram2197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2197_run0 0 0 1 10 (106133392324145) true).map Grid.toRows)
private def box27686_24_gram2197_right : Option (Grid 12) := box27686_24_gram2197_rightRows.map Grid.ofRows
private theorem box27686_24_gram2197_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2197_run0 0 0 1 10 (106133392324145) true = box27686_24_gram2197_right := by decide +kernel

private def box27686_24_gram2198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2197_left.bind (run row27686Orientation.signs 8 0x4051543143a775a154a1a471a371a051))).map Grid.toRows)
private def box27686_24_gram2198_run0 : Option (Grid 12) := box27686_24_gram2198_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2198_run0_eq : (box27686_24_gram2197_left.bind (run row27686Orientation.signs 8 0x4051543143a775a154a1a471a371a051)) = box27686_24_gram2198_run0 := by decide +kernel

private theorem box27686_24_gram2198_run : box27686_24_gram2197_left.bind (run row27686Orientation.signs 8 0x4051543143a775a154a1a471a371a051) = box27686_24_gram2198_run0 :=
  box27686_24_gram2198_run0_eq

private def box27686_24_gram2198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2198_run0 0 0 1 7 (-46904143386227) false).map Grid.toRows)
private def box27686_24_gram2198_left : Option (Grid 12) := box27686_24_gram2198_leftRows.map Grid.ofRows
private theorem box27686_24_gram2198_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2198_run0 0 0 1 7 (-46904143386227) false = box27686_24_gram2198_left := by decide +kernel

private def box27686_24_gram2198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2198_run0 0 0 1 7 (-46904143386227) true).map Grid.toRows)
private def box27686_24_gram2198_right : Option (Grid 12) := box27686_24_gram2198_rightRows.map Grid.ofRows
private theorem box27686_24_gram2198_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2198_run0 0 0 1 7 (-46904143386227) true = box27686_24_gram2198_right := by decide +kernel

private def box27686_24_gram2199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2198_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967586756375978387a195718571954185419731762184909840213063209783817380739143615287a152a1408154715271543184a0849032709840213084a743a78173a0738073904387a175a1a471a371437132717651705187317031))).map Grid.toRows)
private def box27686_24_gram2199_run0 : Option (Grid 12) := box27686_24_gram2199_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2199_run0_eq : (box27686_24_gram2198_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967586756375978387a195718571954185419731762184909840213063209783817380739143615287a152a1408154715271543184a0849032709840213084a743a78173a0738073904387a175a1a471a371437132717651705187317031)) = box27686_24_gram2199_run0 := by decide +kernel

private def box27686_24_gram2199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2199_run0.bind (run row27686Orientation.signs 19 0x63b996b8b39898b6967586756375978387a19571857195418541973176218490984021306320))).map Grid.toRows)
private def box27686_24_gram2199_run32 : Option (Grid 12) := box27686_24_gram2199_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2199_run32_eq : (box27686_24_gram2199_run0.bind (run row27686Orientation.signs 19 0x63b996b8b39898b6967586756375978387a19571857195418541973176218490984021306320)) = box27686_24_gram2199_run32 := by decide +kernel

private theorem box27686_24_gram2199_run : box27686_24_gram2198_left.bind (run row27686Orientation.signs 51 0x63b996b8b39898b6967586756375978387a195718571954185419731762184909840213063209783817380739143615287a152a1408154715271543184a0849032709840213084a743a78173a0738073904387a175a1a471a371437132717651705187317031) = box27686_24_gram2199_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x63b996b8b39898b6967586756375978387a195718571954185419731762184909840213063209783817380739143615287a152a1408154715271543184a0849032709840213084a743a78173a0738073904387a175a1a471a371437132717651705187317031 box27686_24_gram2199_run0_eq (box27686_24_gram2199_run32_eq)

def box27686_24_gram2199 : Tree 12 := .close 51 0x63b996b8b39898b6967586756375978387a195718571954185419731762184909840213063209783817380739143615287a152a1408154715271543184a0849032709840213084a743a78173a0738073904387a175a1a471a371437132717651705187317031
private theorem box27686_24_gram2199_checked : box27686_24_gram2199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2198_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2199_run (by decide +kernel)

private def box27686_24_gram2200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2198_right.bind (run row27686Orientation.signs 32 0x8621618086b960a996b89675867561759783854176219840213061a58173769296729571857195419731a621862184a092a082a08490a9803270a9408073914390436072615287a152a1a27152717651403184a021a043a7a675a07375a1a4715471a3714371a27187317031))).map Grid.toRows)
private def box27686_24_gram2200_run0 : Option (Grid 12) := box27686_24_gram2200_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2200_run0_eq : (box27686_24_gram2198_right.bind (run row27686Orientation.signs 32 0x8621618086b960a996b89675867561759783854176219840213061a58173769296729571857195419731a621862184a092a082a08490a9803270a9408073914390436072615287a152a1a27152717651403184a021a043a7a675a07375a1a4715471a3714371a27187317031)) = box27686_24_gram2200_run0 := by decide +kernel

private def box27686_24_gram2200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2200_run0.bind (run row27686Orientation.signs 22 0x8621618086b960a996b89675867561759783854176219840213061a58173769296729571857195419731a621))).map Grid.toRows)
private def box27686_24_gram2200_run32 : Option (Grid 12) := box27686_24_gram2200_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2200_run32_eq : (box27686_24_gram2200_run0.bind (run row27686Orientation.signs 22 0x8621618086b960a996b89675867561759783854176219840213061a58173769296729571857195419731a621)) = box27686_24_gram2200_run32 := by decide +kernel

private theorem box27686_24_gram2200_run : box27686_24_gram2198_right.bind (run row27686Orientation.signs 54 0x8621618086b960a996b89675867561759783854176219840213061a58173769296729571857195419731a621862184a092a082a08490a9803270a9408073914390436072615287a152a1a27152717651403184a021a043a7a675a07375a1a4715471a3714371a27187317031) = box27686_24_gram2200_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x8621618086b960a996b89675867561759783854176219840213061a58173769296729571857195419731a621862184a092a082a08490a9803270a9408073914390436072615287a152a1a27152717651403184a021a043a7a675a07375a1a4715471a3714371a27187317031 box27686_24_gram2200_run0_eq (box27686_24_gram2200_run32_eq)

def box27686_24_gram2200 : Tree 12 := .close 54 0x8621618086b960a996b89675867561759783854176219840213061a58173769296729571857195419731a621862184a092a082a08490a9803270a9408073914390436072615287a152a1a27152717651403184a021a043a7a675a07375a1a4715471a3714371a27187317031
private theorem box27686_24_gram2200_checked : box27686_24_gram2200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2198_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2200_run (by decide +kernel)

def box27686_24_gram2198 : Tree 12 := .split 8 0x4051543143a775a154a1a471a371a051 1 7 (-46904143386227) box27686_24_gram2199 box27686_24_gram2200
private theorem box27686_24_gram2198_checked : box27686_24_gram2198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2197_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2198_run box27686_24_gram2198_left_eq box27686_24_gram2198_right_eq box27686_24_gram2199_checked box27686_24_gram2200_checked

private def box27686_24_gram2201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2197_right.bind (run row27686Orientation.signs 16 0x4051503184a0327087a1705140515341543143a787a375a154a1a471a371a051))).map Grid.toRows)
private def box27686_24_gram2201_run0 : Option (Grid 12) := box27686_24_gram2201_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2201_run0_eq : (box27686_24_gram2197_right.bind (run row27686Orientation.signs 16 0x4051503184a0327087a1705140515341543143a787a375a154a1a471a371a051)) = box27686_24_gram2201_run0 := by decide +kernel

private theorem box27686_24_gram2201_run : box27686_24_gram2197_right.bind (run row27686Orientation.signs 16 0x4051503184a0327087a1705140515341543143a787a375a154a1a471a371a051) = box27686_24_gram2201_run0 :=
  box27686_24_gram2201_run0_eq

private def box27686_24_gram2201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2201_run0 0 0 1 7 (-46904143386227) false).map Grid.toRows)
private def box27686_24_gram2201_left : Option (Grid 12) := box27686_24_gram2201_leftRows.map Grid.ofRows
private theorem box27686_24_gram2201_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2201_run0 0 0 1 7 (-46904143386227) false = box27686_24_gram2201_left := by decide +kernel

private def box27686_24_gram2201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2201_run0 0 0 1 7 (-46904143386227) true).map Grid.toRows)
private def box27686_24_gram2201_right : Option (Grid 12) := box27686_24_gram2201_rightRows.map Grid.ofRows
private theorem box27686_24_gram2201_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2201_run0 0 0 1 7 (-46904143386227) true = box27686_24_gram2201_right := by decide +kernel

private def box27686_24_gram2202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2201_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675867585939843854395714351974195418621762184a082a084902130914390436152547153715271435132709840213084a743a7a073807387a175a1a4715471a37132717651705175317031))).map Grid.toRows)
private def box27686_24_gram2202_run0 : Option (Grid 12) := box27686_24_gram2202_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2202_run0_eq : (box27686_24_gram2201_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675867585939843854395714351974195418621762184a082a084902130914390436152547153715271435132709840213084a743a7a073807387a175a1a4715471a37132717651705175317031)) = box27686_24_gram2202_run0 := by decide +kernel

private def box27686_24_gram2202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2202_run0.bind (run row27686Orientation.signs 10 0x86b996b898b69675867585939843854395714351))).map Grid.toRows)
private def box27686_24_gram2202_run32 : Option (Grid 12) := box27686_24_gram2202_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2202_run32_eq : (box27686_24_gram2202_run0.bind (run row27686Orientation.signs 10 0x86b996b898b69675867585939843854395714351)) = box27686_24_gram2202_run32 := by decide +kernel

private theorem box27686_24_gram2202_run : box27686_24_gram2201_left.bind (run row27686Orientation.signs 42 0x86b996b898b69675867585939843854395714351974195418621762184a082a084902130914390436152547153715271435132709840213084a743a7a073807387a175a1a4715471a37132717651705175317031) = box27686_24_gram2202_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x86b996b898b69675867585939843854395714351974195418621762184a082a084902130914390436152547153715271435132709840213084a743a7a073807387a175a1a4715471a37132717651705175317031 box27686_24_gram2202_run0_eq (box27686_24_gram2202_run32_eq)

def box27686_24_gram2202 : Tree 12 := .close 42 0x86b996b898b69675867585939843854395714351974195418621762184a082a084902130914390436152547153715271435132709840213084a743a7a073807387a175a1a4715471a37132717651705175317031
private theorem box27686_24_gram2202_checked : box27686_24_gram2202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2201_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2202_run (by decide +kernel)

private def box27686_24_gram2203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2201_right.bind (run row27686Orientation.signs 32 0x81628132826182a0213086b996b8967586756175859397539571a271974195418621762182a0327098402130857391437692a072615252a154715371a2715271705197419231403184a092a084903270a940213043a732a7a07380739143904375a1a471a3714371a27170517031))).map Grid.toRows)
private def box27686_24_gram2203_run0 : Option (Grid 12) := box27686_24_gram2203_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2203_run0_eq : (box27686_24_gram2201_right.bind (run row27686Orientation.signs 32 0x81628132826182a0213086b996b8967586756175859397539571a271974195418621762182a0327098402130857391437692a072615252a154715371a2715271705197419231403184a092a084903270a940213043a732a7a07380739143904375a1a471a3714371a27170517031)) = box27686_24_gram2203_run0 := by decide +kernel

private def box27686_24_gram2203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2203_run0.bind (run row27686Orientation.signs 23 0x81628132826182a0213086b996b8967586756175859397539571a271974195418621762182a03270984021308573))).map Grid.toRows)
private def box27686_24_gram2203_run32 : Option (Grid 12) := box27686_24_gram2203_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2203_run32_eq : (box27686_24_gram2203_run0.bind (run row27686Orientation.signs 23 0x81628132826182a0213086b996b8967586756175859397539571a271974195418621762182a03270984021308573)) = box27686_24_gram2203_run32 := by decide +kernel

private theorem box27686_24_gram2203_run : box27686_24_gram2201_right.bind (run row27686Orientation.signs 55 0x81628132826182a0213086b996b8967586756175859397539571a271974195418621762182a0327098402130857391437692a072615252a154715371a2715271705197419231403184a092a084903270a940213043a732a7a07380739143904375a1a471a3714371a27170517031) = box27686_24_gram2203_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x81628132826182a0213086b996b8967586756175859397539571a271974195418621762182a0327098402130857391437692a072615252a154715371a2715271705197419231403184a092a084903270a940213043a732a7a07380739143904375a1a471a3714371a27170517031 box27686_24_gram2203_run0_eq (box27686_24_gram2203_run32_eq)

def box27686_24_gram2203 : Tree 12 := .close 55 0x81628132826182a0213086b996b8967586756175859397539571a271974195418621762182a0327098402130857391437692a072615252a154715371a2715271705197419231403184a092a084903270a940213043a732a7a07380739143904375a1a471a3714371a27170517031
private theorem box27686_24_gram2203_checked : box27686_24_gram2203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2201_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2203_run (by decide +kernel)

def box27686_24_gram2201 : Tree 12 := .split 16 0x4051503184a0327087a1705140515341543143a787a375a154a1a471a371a051 1 7 (-46904143386227) box27686_24_gram2202 box27686_24_gram2203
private theorem box27686_24_gram2201_checked : box27686_24_gram2201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2197_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2201_run box27686_24_gram2201_left_eq box27686_24_gram2201_right_eq box27686_24_gram2202_checked box27686_24_gram2203_checked

def box27686_24_gram2197 : Tree 12 := .split 3 0x503153717031 1 10 (106133392324145) box27686_24_gram2198 box27686_24_gram2201
private theorem box27686_24_gram2197_checked : box27686_24_gram2197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2196_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2197_run box27686_24_gram2197_left_eq box27686_24_gram2197_right_eq box27686_24_gram2198_checked box27686_24_gram2201_checked

private def box27686_24_gram2204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2196_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759541973154318621762182a098302130321061758173a0738073914387a17621a32143907653904387a26372615282a1a2715271403182a0213082a7a073807354715371437132717651873175317031))).map Grid.toRows)
private def box27686_24_gram2204_run0 : Option (Grid 12) := box27686_24_gram2204_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2204_run0_eq : (box27686_24_gram2196_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759541973154318621762182a098302130321061758173a0738073914387a17621a32143907653904387a26372615282a1a2715271403182a0213082a7a073807354715371437132717651873175317031)) = box27686_24_gram2204_run0 := by decide +kernel

private def box27686_24_gram2204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2204_run0.bind (run row27686Orientation.signs 12 0x86b996b898b696759541973154318621762182a098302130))).map Grid.toRows)
private def box27686_24_gram2204_run32 : Option (Grid 12) := box27686_24_gram2204_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2204_run32_eq : (box27686_24_gram2204_run0.bind (run row27686Orientation.signs 12 0x86b996b898b696759541973154318621762182a098302130)) = box27686_24_gram2204_run32 := by decide +kernel

private theorem box27686_24_gram2204_run : box27686_24_gram2196_right.bind (run row27686Orientation.signs 44 0x86b996b898b696759541973154318621762182a098302130321061758173a0738073914387a17621a32143907653904387a26372615282a1a2715271403182a0213082a7a073807354715371437132717651873175317031) = box27686_24_gram2204_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x86b996b898b696759541973154318621762182a098302130321061758173a0738073914387a17621a32143907653904387a26372615282a1a2715271403182a0213082a7a073807354715371437132717651873175317031 box27686_24_gram2204_run0_eq (box27686_24_gram2204_run32_eq)

def box27686_24_gram2204 : Tree 12 := .close 44 0x86b996b898b696759541973154318621762182a098302130321061758173a0738073914387a17621a32143907653904387a26372615282a1a2715271403182a0213082a7a073807354715371437132717651873175317031
private theorem box27686_24_gram2204_checked : box27686_24_gram2204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2196_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2204_run (by decide +kernel)

def box27686_24_gram2196 : Tree 12 := .split 12 0x3210a27121303210213032102130a051504375a143713271 3 7 (125655761355746) box27686_24_gram2197 box27686_24_gram2204
private theorem box27686_24_gram2196_checked : box27686_24_gram2196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2195_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2196_run box27686_24_gram2196_left_eq box27686_24_gram2196_right_eq box27686_24_gram2197_checked box27686_24_gram2204_checked

private theorem box27686_24_gram2205_run : box27686_24_gram2195_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram2195_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram2195_right

private def box27686_24_gram2205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2195_right 0 0 3 7 (125655761355746) false).map Grid.toRows)
private def box27686_24_gram2205_left : Option (Grid 12) := box27686_24_gram2205_leftRows.map Grid.ofRows
private theorem box27686_24_gram2205_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2195_right 0 0 3 7 (125655761355746) false = box27686_24_gram2205_left := by decide +kernel

private def box27686_24_gram2205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2195_right 0 0 3 7 (125655761355746) true).map Grid.toRows)
private def box27686_24_gram2205_right : Option (Grid 12) := box27686_24_gram2205_rightRows.map Grid.ofRows
private theorem box27686_24_gram2205_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2195_right 0 0 3 7 (125655761355746) true = box27686_24_gram2205_right := by decide +kernel

private def box27686_24_gram2206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2205_left.bind (run row27686Orientation.signs 6 0x2130327032a787a3a3717031))).map Grid.toRows)
private def box27686_24_gram2206_run0 : Option (Grid 12) := box27686_24_gram2206_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2206_run0_eq : (box27686_24_gram2205_left.bind (run row27686Orientation.signs 6 0x2130327032a787a3a3717031)) = box27686_24_gram2206_run0 := by decide +kernel

private theorem box27686_24_gram2206_run : box27686_24_gram2205_left.bind (run row27686Orientation.signs 6 0x2130327032a787a3a3717031) = box27686_24_gram2206_run0 :=
  box27686_24_gram2206_run0_eq

private def box27686_24_gram2206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2206_run0 0 0 1 10 (106133392324145) false).map Grid.toRows)
private def box27686_24_gram2206_left : Option (Grid 12) := box27686_24_gram2206_leftRows.map Grid.ofRows
private theorem box27686_24_gram2206_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2206_run0 0 0 1 10 (106133392324145) false = box27686_24_gram2206_left := by decide +kernel

private def box27686_24_gram2206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2206_run0 0 0 1 10 (106133392324145) true).map Grid.toRows)
private def box27686_24_gram2206_right : Option (Grid 12) := box27686_24_gram2206_rightRows.map Grid.ofRows
private theorem box27686_24_gram2206_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2206_run0 0 0 1 10 (106133392324145) true = box27686_24_gram2206_right := by decide +kernel

private def box27686_24_gram2207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2206_left.bind (run row27686Orientation.signs 4 0x4390403143a7a471))).map Grid.toRows)
private def box27686_24_gram2207_run0 : Option (Grid 12) := box27686_24_gram2207_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2207_run0_eq : (box27686_24_gram2206_left.bind (run row27686Orientation.signs 4 0x4390403143a7a471)) = box27686_24_gram2207_run0 := by decide +kernel

private theorem box27686_24_gram2207_run : box27686_24_gram2206_left.bind (run row27686Orientation.signs 4 0x4390403143a7a471) = box27686_24_gram2207_run0 :=
  box27686_24_gram2207_run0_eq

private def box27686_24_gram2207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2207_run0 0 0 1 7 (-33360155451715) false).map Grid.toRows)
private def box27686_24_gram2207_left : Option (Grid 12) := box27686_24_gram2207_leftRows.map Grid.ofRows
private theorem box27686_24_gram2207_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2207_run0 0 0 1 7 (-33360155451715) false = box27686_24_gram2207_left := by decide +kernel

private def box27686_24_gram2207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2207_run0 0 0 1 7 (-33360155451715) true).map Grid.toRows)
private def box27686_24_gram2207_right : Option (Grid 12) := box27686_24_gram2207_rightRows.map Grid.ofRows
private theorem box27686_24_gram2207_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2207_run0 0 0 1 7 (-33360155451715) true = box27686_24_gram2207_right := by decide +kernel

private def box27686_24_gram2208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2207_left.bind (run row27686Orientation.signs 32 0xb083b3989840b7927692615252a152714051503184a092a0a940213054715371a27197419731403121a0327032a7a0738073914390435043a07287a175a1a471a3714371a2717031))).map Grid.toRows)
private def box27686_24_gram2208_run0 : Option (Grid 12) := box27686_24_gram2208_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2208_run0_eq : (box27686_24_gram2207_left.bind (run row27686Orientation.signs 32 0xb083b3989840b7927692615252a152714051503184a092a0a940213054715371a27197419731403121a0327032a7a0738073914390435043a07287a175a1a471a3714371a2717031)) = box27686_24_gram2208_run0 := by decide +kernel

private def box27686_24_gram2208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2208_run0.bind (run row27686Orientation.signs 4 0xb083b3989840b792))).map Grid.toRows)
private def box27686_24_gram2208_run32 : Option (Grid 12) := box27686_24_gram2208_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2208_run32_eq : (box27686_24_gram2208_run0.bind (run row27686Orientation.signs 4 0xb083b3989840b792)) = box27686_24_gram2208_run32 := by decide +kernel

private theorem box27686_24_gram2208_run : box27686_24_gram2207_left.bind (run row27686Orientation.signs 36 0xb083b3989840b7927692615252a152714051503184a092a0a940213054715371a27197419731403121a0327032a7a0738073914390435043a07287a175a1a471a3714371a2717031) = box27686_24_gram2208_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xb083b3989840b7927692615252a152714051503184a092a0a940213054715371a27197419731403121a0327032a7a0738073914390435043a07287a175a1a471a3714371a2717031 box27686_24_gram2208_run0_eq (box27686_24_gram2208_run32_eq)

private def box27686_24_gram2208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2208_run32 0 0 3 7 (119745042025787) false).map Grid.toRows)
private def box27686_24_gram2208_left : Option (Grid 12) := box27686_24_gram2208_leftRows.map Grid.ofRows
private theorem box27686_24_gram2208_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2208_run32 0 0 3 7 (119745042025787) false = box27686_24_gram2208_left := by decide +kernel

private def box27686_24_gram2208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2208_run32 0 0 3 7 (119745042025787) true).map Grid.toRows)
private def box27686_24_gram2208_right : Option (Grid 12) := box27686_24_gram2208_rightRows.map Grid.ofRows
private theorem box27686_24_gram2208_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2208_run32 0 0 3 7 (119745042025787) true = box27686_24_gram2208_right := by decide +kernel

private def box27686_24_gram2209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2208_left.bind (run row27686Orientation.signs 32 0x21b66175b265b56252a1b281762182a02130b597b19797839143b792615252a1b781b281a27152719541973192a082a0b1a03270a940b7402130b09843a732a7b1978173a073807391439043a072a371437170313270))).map Grid.toRows)
private def box27686_24_gram2209_run0 : Option (Grid 12) := box27686_24_gram2209_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2209_run0_eq : (box27686_24_gram2208_left.bind (run row27686Orientation.signs 32 0x21b66175b265b56252a1b281762182a02130b597b19797839143b792615252a1b781b281a27152719541973192a082a0b1a03270a940b7402130b09843a732a7b1978173a073807391439043a072a371437170313270)) = box27686_24_gram2209_run0 := by decide +kernel

private def box27686_24_gram2209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2209_run0.bind (run row27686Orientation.signs 11 0x21b66175b265b56252a1b281762182a02130b597b197))).map Grid.toRows)
private def box27686_24_gram2209_run32 : Option (Grid 12) := box27686_24_gram2209_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2209_run32_eq : (box27686_24_gram2209_run0.bind (run row27686Orientation.signs 11 0x21b66175b265b56252a1b281762182a02130b597b197)) = box27686_24_gram2209_run32 := by decide +kernel

private theorem box27686_24_gram2209_run : box27686_24_gram2208_left.bind (run row27686Orientation.signs 43 0x21b66175b265b56252a1b281762182a02130b597b19797839143b792615252a1b781b281a27152719541973192a082a0b1a03270a940b7402130b09843a732a7b1978173a073807391439043a072a371437170313270) = box27686_24_gram2209_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x21b66175b265b56252a1b281762182a02130b597b19797839143b792615252a1b781b281a27152719541973192a082a0b1a03270a940b7402130b09843a732a7b1978173a073807391439043a072a371437170313270 box27686_24_gram2209_run0_eq (box27686_24_gram2209_run32_eq)

def box27686_24_gram2209 : Tree 12 := .close 43 0x21b66175b265b56252a1b281762182a02130b597b19797839143b792615252a1b781b281a27152719541973192a082a0b1a03270a940b7402130b09843a732a7b1978173a073807391439043a072a371437170313270
private theorem box27686_24_gram2209_checked : box27686_24_gram2209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2208_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2209_run (by decide +kernel)

private def box27686_24_gram2210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2208_right.bind (run row27686Orientation.signs 32 0x862182a086b996b89675617586739843635287a152a1a27152719541762184a032702130632043a732a78173a073807376929672a0726072a37163715371973187317031))).map Grid.toRows)
private def box27686_24_gram2210_run0 : Option (Grid 12) := box27686_24_gram2210_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2210_run0_eq : (box27686_24_gram2208_right.bind (run row27686Orientation.signs 32 0x862182a086b996b89675617586739843635287a152a1a27152719541762184a032702130632043a732a78173a073807376929672a0726072a37163715371973187317031)) = box27686_24_gram2210_run0 := by decide +kernel

private def box27686_24_gram2210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2210_run0.bind (run row27686Orientation.signs 2 0x862182a0))).map Grid.toRows)
private def box27686_24_gram2210_run32 : Option (Grid 12) := box27686_24_gram2210_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2210_run32_eq : (box27686_24_gram2210_run0.bind (run row27686Orientation.signs 2 0x862182a0)) = box27686_24_gram2210_run32 := by decide +kernel

private theorem box27686_24_gram2210_run : box27686_24_gram2208_right.bind (run row27686Orientation.signs 34 0x862182a086b996b89675617586739843635287a152a1a27152719541762184a032702130632043a732a78173a073807376929672a0726072a37163715371973187317031) = box27686_24_gram2210_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x862182a086b996b89675617586739843635287a152a1a27152719541762184a032702130632043a732a78173a073807376929672a0726072a37163715371973187317031 box27686_24_gram2210_run0_eq (box27686_24_gram2210_run32_eq)

def box27686_24_gram2210 : Tree 12 := .close 34 0x862182a086b996b89675617586739843635287a152a1a27152719541762184a032702130632043a732a78173a073807376929672a0726072a37163715371973187317031
private theorem box27686_24_gram2210_checked : box27686_24_gram2210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2208_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2210_run (by decide +kernel)

def box27686_24_gram2208 : Tree 12 := .split 36 0xb083b3989840b7927692615252a152714051503184a092a0a940213054715371a27197419731403121a0327032a7a0738073914390435043a07287a175a1a471a3714371a2717031 3 7 (119745042025787) box27686_24_gram2209 box27686_24_gram2210
private theorem box27686_24_gram2208_checked : box27686_24_gram2208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2207_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2208_run box27686_24_gram2208_left_eq box27686_24_gram2208_right_eq box27686_24_gram2209_checked box27686_24_gram2210_checked

private def box27686_24_gram2211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2207_right.bind (run row27686Orientation.signs 32 0x98b696758671762186b996b896758675617586736352762198a021306320321021a7857390437692615252a1a971957185715371a2715271974197319231602192a02130321032a721a7a974a07380739143a072607287a175a1a37163714371a271974197317031))).map Grid.toRows)
private def box27686_24_gram2211_run0 : Option (Grid 12) := box27686_24_gram2211_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2211_run0_eq : (box27686_24_gram2207_right.bind (run row27686Orientation.signs 32 0x98b696758671762186b996b896758675617586736352762198a021306320321021a7857390437692615252a1a971957185715371a2715271974197319231602192a02130321032a721a7a974a07380739143a072607287a175a1a37163714371a271974197317031)) = box27686_24_gram2211_run0 := by decide +kernel

private def box27686_24_gram2211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2211_run0.bind (run row27686Orientation.signs 20 0x98b696758671762186b996b896758675617586736352762198a021306320321021a7857390437692))).map Grid.toRows)
private def box27686_24_gram2211_run32 : Option (Grid 12) := box27686_24_gram2211_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2211_run32_eq : (box27686_24_gram2211_run0.bind (run row27686Orientation.signs 20 0x98b696758671762186b996b896758675617586736352762198a021306320321021a7857390437692)) = box27686_24_gram2211_run32 := by decide +kernel

private theorem box27686_24_gram2211_run : box27686_24_gram2207_right.bind (run row27686Orientation.signs 52 0x98b696758671762186b996b896758675617586736352762198a021306320321021a7857390437692615252a1a971957185715371a2715271974197319231602192a02130321032a721a7a974a07380739143a072607287a175a1a37163714371a271974197317031) = box27686_24_gram2211_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x98b696758671762186b996b896758675617586736352762198a021306320321021a7857390437692615252a1a971957185715371a2715271974197319231602192a02130321032a721a7a974a07380739143a072607287a175a1a37163714371a271974197317031 box27686_24_gram2211_run0_eq (box27686_24_gram2211_run32_eq)

def box27686_24_gram2211 : Tree 12 := .close 52 0x98b696758671762186b996b896758675617586736352762198a021306320321021a7857390437692615252a1a971957185715371a2715271974197319231602192a02130321032a721a7a974a07380739143a072607287a175a1a37163714371a271974197317031
private theorem box27686_24_gram2211_checked : box27686_24_gram2211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2207_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2211_run (by decide +kernel)

def box27686_24_gram2207 : Tree 12 := .split 4 0x4390403143a7a471 1 7 (-33360155451715) box27686_24_gram2208 box27686_24_gram2211
private theorem box27686_24_gram2207_checked : box27686_24_gram2207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2206_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2207_run box27686_24_gram2207_left_eq box27686_24_gram2207_right_eq box27686_24_gram2208_checked box27686_24_gram2211_checked

private def box27686_24_gram2212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2206_right.bind (run row27686Orientation.signs 28 0x86b996b898b696718671973176219830617576212130321021a7615252a1a27152712130321021a776a2a271213032a7807387a175a1a371))).map Grid.toRows)
private def box27686_24_gram2212_run0 : Option (Grid 12) := box27686_24_gram2212_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2212_run0_eq : (box27686_24_gram2206_right.bind (run row27686Orientation.signs 28 0x86b996b898b696718671973176219830617576212130321021a7615252a1a27152712130321021a776a2a271213032a7807387a175a1a371)) = box27686_24_gram2212_run0 := by decide +kernel

private theorem box27686_24_gram2212_run : box27686_24_gram2206_right.bind (run row27686Orientation.signs 28 0x86b996b898b696718671973176219830617576212130321021a7615252a1a27152712130321021a776a2a271213032a7807387a175a1a371) = box27686_24_gram2212_run0 :=
  box27686_24_gram2212_run0_eq

def box27686_24_gram2212 : Tree 12 := .close 28 0x86b996b898b696718671973176219830617576212130321021a7615252a1a27152712130321021a776a2a271213032a7807387a175a1a371
private theorem box27686_24_gram2212_checked : box27686_24_gram2212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2206_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2212_run (by decide +kernel)

def box27686_24_gram2206 : Tree 12 := .split 6 0x2130327032a787a3a3717031 1 10 (106133392324145) box27686_24_gram2207 box27686_24_gram2212
private theorem box27686_24_gram2206_checked : box27686_24_gram2206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2205_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2206_run box27686_24_gram2206_left_eq box27686_24_gram2206_right_eq box27686_24_gram2207_checked box27686_24_gram2212_checked

private def box27686_24_gram2213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2205_right.bind (run row27686Orientation.signs 17 0x9741973121303210213032102130321091439043213032a75043a371437187317031))).map Grid.toRows)
private def box27686_24_gram2213_run0 : Option (Grid 12) := box27686_24_gram2213_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2213_run0_eq : (box27686_24_gram2205_right.bind (run row27686Orientation.signs 17 0x9741973121303210213032102130321091439043213032a75043a371437187317031)) = box27686_24_gram2213_run0 := by decide +kernel

private theorem box27686_24_gram2213_run : box27686_24_gram2205_right.bind (run row27686Orientation.signs 17 0x9741973121303210213032102130321091439043213032a75043a371437187317031) = box27686_24_gram2213_run0 :=
  box27686_24_gram2213_run0_eq

private def box27686_24_gram2213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2213_run0 0 0 1 10 (106133392324145) false).map Grid.toRows)
private def box27686_24_gram2213_left : Option (Grid 12) := box27686_24_gram2213_leftRows.map Grid.ofRows
private theorem box27686_24_gram2213_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2213_run0 0 0 1 10 (106133392324145) false = box27686_24_gram2213_left := by decide +kernel

private def box27686_24_gram2213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2213_run0 0 0 1 10 (106133392324145) true).map Grid.toRows)
private def box27686_24_gram2213_right : Option (Grid 12) := box27686_24_gram2213_rightRows.map Grid.ofRows
private theorem box27686_24_gram2213_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2213_run0 0 0 1 10 (106133392324145) true = box27686_24_gram2213_right := by decide +kernel

private def box27686_24_gram2214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2213_left.bind (run row27686Orientation.signs 28 0x70627681608186b996b896758675617587a185a186717621983061a5857381738073607287a1957153717051a62176a2615275a152a1a271))).map Grid.toRows)
private def box27686_24_gram2214_run0 : Option (Grid 12) := box27686_24_gram2214_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2214_run0_eq : (box27686_24_gram2213_left.bind (run row27686Orientation.signs 28 0x70627681608186b996b896758675617587a185a186717621983061a5857381738073607287a1957153717051a62176a2615275a152a1a271)) = box27686_24_gram2214_run0 := by decide +kernel

private theorem box27686_24_gram2214_run : box27686_24_gram2213_left.bind (run row27686Orientation.signs 28 0x70627681608186b996b896758675617587a185a186717621983061a5857381738073607287a1957153717051a62176a2615275a152a1a271) = box27686_24_gram2214_run0 :=
  box27686_24_gram2214_run0_eq

def box27686_24_gram2214 : Tree 12 := .close 28 0x70627681608186b996b896758675617587a185a186717621983061a5857381738073607287a1957153717051a62176a2615275a152a1a271
private theorem box27686_24_gram2214_checked : box27686_24_gram2214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2213_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2214_run (by decide +kernel)

private def box27686_24_gram2215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2213_right.bind (run row27686Orientation.signs 9 0x321032a721a7a271a3212130321021a7a271))).map Grid.toRows)
private def box27686_24_gram2215_run0 : Option (Grid 12) := box27686_24_gram2215_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2215_run0_eq : (box27686_24_gram2213_right.bind (run row27686Orientation.signs 9 0x321032a721a7a271a3212130321021a7a271)) = box27686_24_gram2215_run0 := by decide +kernel

private theorem box27686_24_gram2215_run : box27686_24_gram2213_right.bind (run row27686Orientation.signs 9 0x321032a721a7a271a3212130321021a7a271) = box27686_24_gram2215_run0 :=
  box27686_24_gram2215_run0_eq

def box27686_24_gram2215 : Tree 12 := .close 9 0x321032a721a7a271a3212130321021a7a271
private theorem box27686_24_gram2215_checked : box27686_24_gram2215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2213_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2215_run (by decide +kernel)

def box27686_24_gram2213 : Tree 12 := .split 17 0x9741973121303210213032102130321091439043213032a75043a371437187317031 1 10 (106133392324145) box27686_24_gram2214 box27686_24_gram2215
private theorem box27686_24_gram2213_checked : box27686_24_gram2213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2205_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2213_run box27686_24_gram2213_left_eq box27686_24_gram2213_right_eq box27686_24_gram2214_checked box27686_24_gram2215_checked

def box27686_24_gram2205 : Tree 12 := .split 0 0x0 3 7 (125655761355746) box27686_24_gram2206 box27686_24_gram2213
private theorem box27686_24_gram2205_checked : box27686_24_gram2205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2195_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2205_run box27686_24_gram2205_left_eq box27686_24_gram2205_right_eq box27686_24_gram2206_checked box27686_24_gram2213_checked

def box27686_24_gram2195 : Tree 12 := .split 0 0x0 1 7 (-40132149418971) box27686_24_gram2196 box27686_24_gram2205
theorem box27686_24_gram2195_checked : box27686_24_gram2195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2177_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2195_run box27686_24_gram2195_left_eq box27686_24_gram2195_right_eq box27686_24_gram2196_checked box27686_24_gram2205_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
