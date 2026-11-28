module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box10.Bounds

/-! # Gram checks for row 27768 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27768_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram54_right.bind (run row27768Orientation.signs 9 0x73a1a32182a7764252a1a271a25152103210))).map Grid.toRows)
private def box27768_10_gram70_run0 : Option (Grid 12) := box27768_10_gram70_run0Rows.map Grid.ofRows
private theorem box27768_10_gram70_run0_eq : (box27768_10_gram54_right.bind (run row27768Orientation.signs 9 0x73a1a32182a7764252a1a271a25152103210)) = box27768_10_gram70_run0 := by decide +kernel

private theorem box27768_10_gram70_run : box27768_10_gram54_right.bind (run row27768Orientation.signs 9 0x73a1a32182a7764252a1a271a25152103210) = box27768_10_gram70_run0 :=
  box27768_10_gram70_run0_eq

private def box27768_10_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram70_run0 0 0 0 5 (140631616471862) false).map Grid.toRows)
private def box27768_10_gram70_left : Option (Grid 12) := box27768_10_gram70_leftRows.map Grid.ofRows
private theorem box27768_10_gram70_left_eq : splitChild? row27768Orientation.signs box27768_10_gram70_run0 0 0 0 5 (140631616471862) false = box27768_10_gram70_left := by decide +kernel

private def box27768_10_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram70_run0 0 0 0 5 (140631616471862) true).map Grid.toRows)
private def box27768_10_gram70_right : Option (Grid 12) := box27768_10_gram70_rightRows.map Grid.ofRows
private theorem box27768_10_gram70_right_eq : splitChild? row27768Orientation.signs box27768_10_gram70_run0 0 0 0 5 (140631616471862) true = box27768_10_gram70_right := by decide +kernel

private def box27768_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram70_left.bind (run row27768Orientation.signs 6 0x905395406320905340515310))).map Grid.toRows)
private def box27768_10_gram71_run0 : Option (Grid 12) := box27768_10_gram71_run0Rows.map Grid.ofRows
private theorem box27768_10_gram71_run0_eq : (box27768_10_gram70_left.bind (run row27768Orientation.signs 6 0x905395406320905340515310)) = box27768_10_gram71_run0 := by decide +kernel

private theorem box27768_10_gram71_run : box27768_10_gram70_left.bind (run row27768Orientation.signs 6 0x905395406320905340515310) = box27768_10_gram71_run0 :=
  box27768_10_gram71_run0_eq

private def box27768_10_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram71_run0 0 0 1 2 (72964231686107) false).map Grid.toRows)
private def box27768_10_gram71_left : Option (Grid 12) := box27768_10_gram71_leftRows.map Grid.ofRows
private theorem box27768_10_gram71_left_eq : splitChild? row27768Orientation.signs box27768_10_gram71_run0 0 0 1 2 (72964231686107) false = box27768_10_gram71_left := by decide +kernel

private def box27768_10_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram71_run0 0 0 1 2 (72964231686107) true).map Grid.toRows)
private def box27768_10_gram71_right : Option (Grid 12) := box27768_10_gram71_rightRows.map Grid.ofRows
private theorem box27768_10_gram71_right_eq : splitChild? row27768Orientation.signs box27768_10_gram71_run0 0 0 1 2 (72964231686107) true = box27768_10_gram71_right := by decide +kernel

private def box27768_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram71_left.bind (run row27768Orientation.signs 10 0xa321a021602161526052a03282a1a27152103210))).map Grid.toRows)
private def box27768_10_gram72_run0 : Option (Grid 12) := box27768_10_gram72_run0Rows.map Grid.ofRows
private theorem box27768_10_gram72_run0_eq : (box27768_10_gram71_left.bind (run row27768Orientation.signs 10 0xa321a021602161526052a03282a1a27152103210)) = box27768_10_gram72_run0 := by decide +kernel

private theorem box27768_10_gram72_run : box27768_10_gram71_left.bind (run row27768Orientation.signs 10 0xa321a021602161526052a03282a1a27152103210) = box27768_10_gram72_run0 :=
  box27768_10_gram72_run0_eq

private def box27768_10_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram72_run0 0 0 0 5 (129428272864710) false).map Grid.toRows)
private def box27768_10_gram72_left : Option (Grid 12) := box27768_10_gram72_leftRows.map Grid.ofRows
private theorem box27768_10_gram72_left_eq : splitChild? row27768Orientation.signs box27768_10_gram72_run0 0 0 0 5 (129428272864710) false = box27768_10_gram72_left := by decide +kernel

private def box27768_10_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram72_run0 0 0 0 5 (129428272864710) true).map Grid.toRows)
private def box27768_10_gram72_right : Option (Grid 12) := box27768_10_gram72_rightRows.map Grid.ofRows
private theorem box27768_10_gram72_right_eq : splitChild? row27768Orientation.signs box27768_10_gram72_run0 0 0 0 5 (129428272864710) true = box27768_10_gram72_right := by decide +kernel

private def box27768_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram72_left.bind (run row27768Orientation.signs 15 0x9650964098b6905386717621965091509640954061526052405153105210))).map Grid.toRows)
private def box27768_10_gram73_run0 : Option (Grid 12) := box27768_10_gram73_run0Rows.map Grid.ofRows
private theorem box27768_10_gram73_run0_eq : (box27768_10_gram72_left.bind (run row27768Orientation.signs 15 0x9650964098b6905386717621965091509640954061526052405153105210)) = box27768_10_gram73_run0 := by decide +kernel

private theorem box27768_10_gram73_run : box27768_10_gram72_left.bind (run row27768Orientation.signs 15 0x9650964098b6905386717621965091509640954061526052405153105210) = box27768_10_gram73_run0 :=
  box27768_10_gram73_run0_eq

private def box27768_10_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram73_run0 0 0 1 2 (64871146215797) false).map Grid.toRows)
private def box27768_10_gram73_left : Option (Grid 12) := box27768_10_gram73_leftRows.map Grid.ofRows
private theorem box27768_10_gram73_left_eq : splitChild? row27768Orientation.signs box27768_10_gram73_run0 0 0 1 2 (64871146215797) false = box27768_10_gram73_left := by decide +kernel

private def box27768_10_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram73_run0 0 0 1 2 (64871146215797) true).map Grid.toRows)
private def box27768_10_gram73_right : Option (Grid 12) := box27768_10_gram73_rightRows.map Grid.ofRows
private theorem box27768_10_gram73_right_eq : splitChild? row27768Orientation.signs box27768_10_gram73_run0 0 0 1 2 (64871146215797) true = box27768_10_gram73_right := by decide +kernel

private def box27768_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram73_left.bind (run row27768Orientation.signs 28 0x8162813282a1a271826186b996b898b682b686a5b264715485938193a653635261529832753282a1a2719231a32173216321521042103210))).map Grid.toRows)
private def box27768_10_gram74_run0 : Option (Grid 12) := box27768_10_gram74_run0Rows.map Grid.ofRows
private theorem box27768_10_gram74_run0_eq : (box27768_10_gram73_left.bind (run row27768Orientation.signs 28 0x8162813282a1a271826186b996b898b682b686a5b264715485938193a653635261529832753282a1a2719231a32173216321521042103210)) = box27768_10_gram74_run0 := by decide +kernel

private theorem box27768_10_gram74_run : box27768_10_gram73_left.bind (run row27768Orientation.signs 28 0x8162813282a1a271826186b996b898b682b686a5b264715485938193a653635261529832753282a1a2719231a32173216321521042103210) = box27768_10_gram74_run0 :=
  box27768_10_gram74_run0_eq

def box27768_10_gram74 : Tree 12 := .close 28 0x8162813282a1a271826186b996b898b682b686a5b264715485938193a653635261529832753282a1a2719231a32173216321521042103210
private theorem box27768_10_gram74_checked : box27768_10_gram74.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram73_left = true :=
  Tree.checkToFrom_close_eq box27768_10_gram74_run (by decide +kernel)

private def box27768_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram73_right.bind (run row27768Orientation.signs 22 0x63b996b8b3a8b39898b6983282a18671a271965096407154635261526052753292317621a321732152103210))).map Grid.toRows)
private def box27768_10_gram75_run0 : Option (Grid 12) := box27768_10_gram75_run0Rows.map Grid.ofRows
private theorem box27768_10_gram75_run0_eq : (box27768_10_gram73_right.bind (run row27768Orientation.signs 22 0x63b996b8b3a8b39898b6983282a18671a271965096407154635261526052753292317621a321732152103210)) = box27768_10_gram75_run0 := by decide +kernel

private theorem box27768_10_gram75_run : box27768_10_gram73_right.bind (run row27768Orientation.signs 22 0x63b996b8b3a8b39898b6983282a18671a271965096407154635261526052753292317621a321732152103210) = box27768_10_gram75_run0 :=
  box27768_10_gram75_run0_eq

def box27768_10_gram75 : Tree 12 := .close 22 0x63b996b8b3a8b39898b6983282a18671a271965096407154635261526052753292317621a321732152103210
private theorem box27768_10_gram75_checked : box27768_10_gram75.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram73_right = true :=
  Tree.checkToFrom_close_eq box27768_10_gram75_run (by decide +kernel)

def box27768_10_gram73 : Tree 12 := .split 15 0x9650964098b6905386717621965091509640954061526052405153105210 1 2 (64871146215797) box27768_10_gram74 box27768_10_gram75
private theorem box27768_10_gram73_checked : box27768_10_gram73.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram72_left = true :=
  Tree.checkToFrom_split_eq box27768_10_gram73_run box27768_10_gram73_left_eq box27768_10_gram73_right_eq box27768_10_gram74_checked box27768_10_gram75_checked

private def box27768_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram72_right.bind (run row27768Orientation.signs 32 0x90a8a09898b698a5a0958064a95480a38593a983a953a453a3828432867182619650954086b996b898b682b684a5a095b2648593819390539832923196509640954086b998b691549053a95298328671923176216021965043509150964095409053a452615260524251405160216150954053105210))).map Grid.toRows)
private def box27768_10_gram76_run0 : Option (Grid 12) := box27768_10_gram76_run0Rows.map Grid.ofRows
private theorem box27768_10_gram76_run0_eq : (box27768_10_gram72_right.bind (run row27768Orientation.signs 32 0x90a8a09898b698a5a0958064a95480a38593a983a953a453a3828432867182619650954086b996b898b682b684a5a095b2648593819390539832923196509640954086b998b691549053a95298328671923176216021965043509150964095409053a452615260524251405160216150954053105210)) = box27768_10_gram76_run0 := by decide +kernel

private def box27768_10_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram76_run0.bind (run row27768Orientation.signs 27 0x90a8a09898b698a5a0958064a95480a38593a983a953a453a3828432867182619650954086b996b898b682b684a5a095b26485938193))).map Grid.toRows)
private def box27768_10_gram76_run32 : Option (Grid 12) := box27768_10_gram76_run32Rows.map Grid.ofRows
private theorem box27768_10_gram76_run32_eq : (box27768_10_gram76_run0.bind (run row27768Orientation.signs 27 0x90a8a09898b698a5a0958064a95480a38593a983a953a453a3828432867182619650954086b996b898b682b684a5a095b26485938193)) = box27768_10_gram76_run32 := by decide +kernel

private theorem box27768_10_gram76_run : box27768_10_gram72_right.bind (run row27768Orientation.signs 59 0x90a8a09898b698a5a0958064a95480a38593a983a953a453a3828432867182619650954086b996b898b682b684a5a095b2648593819390539832923196509640954086b998b691549053a95298328671923176216021965043509150964095409053a452615260524251405160216150954053105210) = box27768_10_gram76_run32 :=
  run_from_eq row27768Orientation.signs 32 27 0x90a8a09898b698a5a0958064a95480a38593a983a953a453a3828432867182619650954086b996b898b682b684a5a095b2648593819390539832923196509640954086b998b691549053a95298328671923176216021965043509150964095409053a452615260524251405160216150954053105210 box27768_10_gram76_run0_eq (box27768_10_gram76_run32_eq)

def box27768_10_gram76 : Tree 12 := .close 59 0x90a8a09898b698a5a0958064a95480a38593a983a953a453a3828432867182619650954086b996b898b682b684a5a095b2648593819390539832923196509640954086b998b691549053a95298328671923176216021965043509150964095409053a452615260524251405160216150954053105210
private theorem box27768_10_gram76_checked : box27768_10_gram76.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram72_right = true :=
  Tree.checkToFrom_close_eq box27768_10_gram76_run (by decide +kernel)

def box27768_10_gram72 : Tree 12 := .split 10 0xa321a021602161526052a03282a1a27152103210 0 5 (129428272864710) box27768_10_gram73 box27768_10_gram76
private theorem box27768_10_gram72_checked : box27768_10_gram72.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram71_left = true :=
  Tree.checkToFrom_split_eq box27768_10_gram72_run box27768_10_gram72_left_eq box27768_10_gram72_right_eq box27768_10_gram73_checked box27768_10_gram76_checked

private def box27768_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram71_right.bind (run row27768Orientation.signs 11 0x7321a974975471547532a452615252a1732152103210))).map Grid.toRows)
private def box27768_10_gram77_run0 : Option (Grid 12) := box27768_10_gram77_run0Rows.map Grid.ofRows
private theorem box27768_10_gram77_run0_eq : (box27768_10_gram71_right.bind (run row27768Orientation.signs 11 0x7321a974975471547532a452615252a1732152103210)) = box27768_10_gram77_run0 := by decide +kernel

private theorem box27768_10_gram77_run : box27768_10_gram71_right.bind (run row27768Orientation.signs 11 0x7321a974975471547532a452615252a1732152103210) = box27768_10_gram77_run0 :=
  box27768_10_gram77_run0_eq

private def box27768_10_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram77_run0 0 0 0 5 (129428272864710) false).map Grid.toRows)
private def box27768_10_gram77_left : Option (Grid 12) := box27768_10_gram77_leftRows.map Grid.ofRows
private theorem box27768_10_gram77_left_eq : splitChild? row27768Orientation.signs box27768_10_gram77_run0 0 0 0 5 (129428272864710) false = box27768_10_gram77_left := by decide +kernel

private def box27768_10_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram77_run0 0 0 0 5 (129428272864710) true).map Grid.toRows)
private def box27768_10_gram77_right : Option (Grid 12) := box27768_10_gram77_rightRows.map Grid.ofRows
private theorem box27768_10_gram77_right_eq : splitChild? row27768Orientation.signs box27768_10_gram77_run0 0 0 0 5 (129428272864710) true = box27768_10_gram77_right := by decide +kernel

private def box27768_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram77_left.bind (run row27768Orientation.signs 32 0x98b69650964063b9b39898b671549053983287a175a1867176219650964095407154827392539053753287a175a17321602191509540715490536152605275324051954053105210))).map Grid.toRows)
private def box27768_10_gram78_run0 : Option (Grid 12) := box27768_10_gram78_run0Rows.map Grid.ofRows
private theorem box27768_10_gram78_run0_eq : (box27768_10_gram77_left.bind (run row27768Orientation.signs 32 0x98b69650964063b9b39898b671549053983287a175a1867176219650964095407154827392539053753287a175a17321602191509540715490536152605275324051954053105210)) = box27768_10_gram78_run0 := by decide +kernel

private def box27768_10_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram78_run0.bind (run row27768Orientation.signs 4 0x98b69650964063b9))).map Grid.toRows)
private def box27768_10_gram78_run32 : Option (Grid 12) := box27768_10_gram78_run32Rows.map Grid.ofRows
private theorem box27768_10_gram78_run32_eq : (box27768_10_gram78_run0.bind (run row27768Orientation.signs 4 0x98b69650964063b9)) = box27768_10_gram78_run32 := by decide +kernel

private theorem box27768_10_gram78_run : box27768_10_gram77_left.bind (run row27768Orientation.signs 36 0x98b69650964063b9b39898b671549053983287a175a1867176219650964095407154827392539053753287a175a17321602191509540715490536152605275324051954053105210) = box27768_10_gram78_run32 :=
  run_from_eq row27768Orientation.signs 32 4 0x98b69650964063b9b39898b671549053983287a175a1867176219650964095407154827392539053753287a175a17321602191509540715490536152605275324051954053105210 box27768_10_gram78_run0_eq (box27768_10_gram78_run32_eq)

private def box27768_10_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram78_run32 0 0 1 2 (81057317156416) false).map Grid.toRows)
private def box27768_10_gram78_left : Option (Grid 12) := box27768_10_gram78_leftRows.map Grid.ofRows
private theorem box27768_10_gram78_left_eq : splitChild? row27768Orientation.signs box27768_10_gram78_run32 0 0 1 2 (81057317156416) false = box27768_10_gram78_left := by decide +kernel

private def box27768_10_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_10_gram78_run32 0 0 1 2 (81057317156416) true).map Grid.toRows)
private def box27768_10_gram78_right : Option (Grid 12) := box27768_10_gram78_rightRows.map Grid.ofRows
private theorem box27768_10_gram78_right_eq : splitChild? row27768Orientation.signs box27768_10_gram78_run32 0 0 1 2 (81057317156416) true = box27768_10_gram78_right := by decide +kernel

private def box27768_10_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram78_left.bind (run row27768Orientation.signs 16 0xa6818671a62186b996b898b681936152983282a18671a2519231762152103210))).map Grid.toRows)
private def box27768_10_gram79_run0 : Option (Grid 12) := box27768_10_gram79_run0Rows.map Grid.ofRows
private theorem box27768_10_gram79_run0_eq : (box27768_10_gram78_left.bind (run row27768Orientation.signs 16 0xa6818671a62186b996b898b681936152983282a18671a2519231762152103210)) = box27768_10_gram79_run0 := by decide +kernel

private theorem box27768_10_gram79_run : box27768_10_gram78_left.bind (run row27768Orientation.signs 16 0xa6818671a62186b996b898b681936152983282a18671a2519231762152103210) = box27768_10_gram79_run0 :=
  box27768_10_gram79_run0_eq

def box27768_10_gram79 : Tree 12 := .close 16 0xa6818671a62186b996b898b681936152983282a18671a2519231762152103210
private theorem box27768_10_gram79_checked : box27768_10_gram79.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram78_left = true :=
  Tree.checkToFrom_close_eq box27768_10_gram79_run (by decide +kernel)

private def box27768_10_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram78_right.bind (run row27768Orientation.signs 16 0x826186b996b898b68193867363526152983282a1a25192317621732152103210))).map Grid.toRows)
private def box27768_10_gram80_run0 : Option (Grid 12) := box27768_10_gram80_run0Rows.map Grid.ofRows
private theorem box27768_10_gram80_run0_eq : (box27768_10_gram78_right.bind (run row27768Orientation.signs 16 0x826186b996b898b68193867363526152983282a1a25192317621732152103210)) = box27768_10_gram80_run0 := by decide +kernel

private theorem box27768_10_gram80_run : box27768_10_gram78_right.bind (run row27768Orientation.signs 16 0x826186b996b898b68193867363526152983282a1a25192317621732152103210) = box27768_10_gram80_run0 :=
  box27768_10_gram80_run0_eq

def box27768_10_gram80 : Tree 12 := .close 16 0x826186b996b898b68193867363526152983282a1a25192317621732152103210
private theorem box27768_10_gram80_checked : box27768_10_gram80.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram78_right = true :=
  Tree.checkToFrom_close_eq box27768_10_gram80_run (by decide +kernel)

def box27768_10_gram78 : Tree 12 := .split 36 0x98b69650964063b9b39898b671549053983287a175a1867176219650964095407154827392539053753287a175a17321602191509540715490536152605275324051954053105210 1 2 (81057317156416) box27768_10_gram79 box27768_10_gram80
private theorem box27768_10_gram78_checked : box27768_10_gram78.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram77_left = true :=
  Tree.checkToFrom_split_eq box27768_10_gram78_run box27768_10_gram78_left_eq box27768_10_gram78_right_eq box27768_10_gram79_checked box27768_10_gram80_checked

private def box27768_10_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram77_right.bind (run row27768Orientation.signs 32 0x63b996b8b39898b698a596a5a974a954975485736352753287a152a186718571a621762173219650954071a5a475a175905361526052753240516021954053105210))).map Grid.toRows)
private def box27768_10_gram81_run0 : Option (Grid 12) := box27768_10_gram81_run0Rows.map Grid.ofRows
private theorem box27768_10_gram81_run0_eq : (box27768_10_gram77_right.bind (run row27768Orientation.signs 32 0x63b996b8b39898b698a596a5a974a954975485736352753287a152a186718571a621762173219650954071a5a475a175905361526052753240516021954053105210)) = box27768_10_gram81_run0 := by decide +kernel

private def box27768_10_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram81_run0.bind (run row27768Orientation.signs 1 0x63b9))).map Grid.toRows)
private def box27768_10_gram81_run32 : Option (Grid 12) := box27768_10_gram81_run32Rows.map Grid.ofRows
private theorem box27768_10_gram81_run32_eq : (box27768_10_gram81_run0.bind (run row27768Orientation.signs 1 0x63b9)) = box27768_10_gram81_run32 := by decide +kernel

private theorem box27768_10_gram81_run : box27768_10_gram77_right.bind (run row27768Orientation.signs 33 0x63b996b8b39898b698a596a5a974a954975485736352753287a152a186718571a621762173219650954071a5a475a175905361526052753240516021954053105210) = box27768_10_gram81_run32 :=
  run_from_eq row27768Orientation.signs 32 1 0x63b996b8b39898b698a596a5a974a954975485736352753287a152a186718571a621762173219650954071a5a475a175905361526052753240516021954053105210 box27768_10_gram81_run0_eq (box27768_10_gram81_run32_eq)

def box27768_10_gram81 : Tree 12 := .close 33 0x63b996b8b39898b698a596a5a974a954975485736352753287a152a186718571a621762173219650954071a5a475a175905361526052753240516021954053105210
private theorem box27768_10_gram81_checked : box27768_10_gram81.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram77_right = true :=
  Tree.checkToFrom_close_eq box27768_10_gram81_run (by decide +kernel)

def box27768_10_gram77 : Tree 12 := .split 11 0x7321a974975471547532a452615252a1732152103210 0 5 (129428272864710) box27768_10_gram78 box27768_10_gram81
private theorem box27768_10_gram77_checked : box27768_10_gram77.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram71_right = true :=
  Tree.checkToFrom_split_eq box27768_10_gram77_run box27768_10_gram77_left_eq box27768_10_gram77_right_eq box27768_10_gram78_checked box27768_10_gram81_checked

def box27768_10_gram71 : Tree 12 := .split 6 0x905395406320905340515310 1 2 (72964231686107) box27768_10_gram72 box27768_10_gram77
private theorem box27768_10_gram71_checked : box27768_10_gram71.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram70_left = true :=
  Tree.checkToFrom_split_eq box27768_10_gram71_run box27768_10_gram71_left_eq box27768_10_gram71_right_eq box27768_10_gram72_checked box27768_10_gram77_checked

private def box27768_10_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram70_right.bind (run row27768Orientation.signs 32 0x864086b996b898b660848043605298a084a09650964086404310a09550946084a95490538043605253418431403184a0439095404310a0955094a9749754905380435341403184a043909540431084a5a095a47580a390535043a95275328571534192314031a02143909540a095a3547354954391439043a952a0427532a03253419231a321439091509540431092539053a452a251425140514350954053105210))).map Grid.toRows)
private def box27768_10_gram82_run0 : Option (Grid 12) := box27768_10_gram82_run0Rows.map Grid.ofRows
private theorem box27768_10_gram82_run0_eq : (box27768_10_gram70_right.bind (run row27768Orientation.signs 32 0x864086b996b898b660848043605298a084a09650964086404310a09550946084a95490538043605253418431403184a0439095404310a0955094a9749754905380435341403184a043909540431084a5a095a47580a390535043a95275328571534192314031a02143909540a095a3547354954391439043a952a0427532a03253419231a321439091509540431092539053a452a251425140514350954053105210)) = box27768_10_gram82_run0 := by decide +kernel

private def box27768_10_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram82_run0.bind (run row27768Orientation.signs 32 0x864086b996b898b660848043605298a084a09650964086404310a09550946084a95490538043605253418431403184a0439095404310a0955094a9749754905380435341403184a043909540431084a5a095a47580a390535043a952753285715341))).map Grid.toRows)
private def box27768_10_gram82_run32 : Option (Grid 12) := box27768_10_gram82_run32Rows.map Grid.ofRows
private theorem box27768_10_gram82_run32_eq : (box27768_10_gram82_run0.bind (run row27768Orientation.signs 32 0x864086b996b898b660848043605298a084a09650964086404310a09550946084a95490538043605253418431403184a0439095404310a0955094a9749754905380435341403184a043909540431084a5a095a47580a390535043a952753285715341)) = box27768_10_gram82_run32 := by decide +kernel

private def box27768_10_gram82_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_10_gram82_run32.bind (run row27768Orientation.signs 17 0x864086b996b898b660848043605298a084a09650964086404310a09550946084a954))).map Grid.toRows)
private def box27768_10_gram82_run64 : Option (Grid 12) := box27768_10_gram82_run64Rows.map Grid.ofRows
private theorem box27768_10_gram82_run64_eq : (box27768_10_gram82_run32.bind (run row27768Orientation.signs 17 0x864086b996b898b660848043605298a084a09650964086404310a09550946084a954)) = box27768_10_gram82_run64 := by decide +kernel

private theorem box27768_10_gram82_run : box27768_10_gram70_right.bind (run row27768Orientation.signs 81 0x864086b996b898b660848043605298a084a09650964086404310a09550946084a95490538043605253418431403184a0439095404310a0955094a9749754905380435341403184a043909540431084a5a095a47580a390535043a95275328571534192314031a02143909540a095a3547354954391439043a952a0427532a03253419231a321439091509540431092539053a452a251425140514350954053105210) = box27768_10_gram82_run64 :=
  run_from_eq row27768Orientation.signs 32 49 0x864086b996b898b660848043605298a084a09650964086404310a09550946084a95490538043605253418431403184a0439095404310a0955094a9749754905380435341403184a043909540431084a5a095a47580a390535043a95275328571534192314031a02143909540a095a3547354954391439043a952a0427532a03253419231a321439091509540431092539053a452a251425140514350954053105210 box27768_10_gram82_run0_eq (run_from_eq row27768Orientation.signs 32 17 0x864086b996b898b660848043605298a084a09650964086404310a09550946084a95490538043605253418431403184a0439095404310a0955094a9749754905380435341403184a043909540431084a5a095a47580a390535043a952753285715341 box27768_10_gram82_run32_eq (box27768_10_gram82_run64_eq))

def box27768_10_gram82 : Tree 12 := .close 81 0x864086b996b898b660848043605298a084a09650964086404310a09550946084a95490538043605253418431403184a0439095404310a0955094a9749754905380435341403184a043909540431084a5a095a47580a390535043a95275328571534192314031a02143909540a095a3547354954391439043a952a0427532a03253419231a321439091509540431092539053a452a251425140514350954053105210
private theorem box27768_10_gram82_checked : box27768_10_gram82.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram70_right = true :=
  Tree.checkToFrom_close_eq box27768_10_gram82_run (by decide +kernel)

def box27768_10_gram70 : Tree 12 := .split 9 0x73a1a32182a7764252a1a271a25152103210 0 5 (140631616471862) box27768_10_gram71 box27768_10_gram82
theorem box27768_10_gram70_checked : box27768_10_gram70.checkToFrom row27768Orientation.signs (fun _ => false) box27768_10_gram54_right = true :=
  Tree.checkToFrom_split_eq box27768_10_gram70_run box27768_10_gram70_left_eq box27768_10_gram70_right_eq box27768_10_gram71_checked box27768_10_gram82_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
