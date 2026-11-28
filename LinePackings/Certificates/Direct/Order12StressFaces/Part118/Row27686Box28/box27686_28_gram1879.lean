module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram1879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1878_left.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box27686_28_gram1879_run0 : Option (Grid 12) := box27686_28_gram1879_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1879_run0_eq : (box27686_28_gram1878_left.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_28_gram1879_run0 := by decide +kernel

private theorem box27686_28_gram1879_run : box27686_28_gram1878_left.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_28_gram1879_run0 :=
  box27686_28_gram1879_run0_eq

private def box27686_28_gram1879_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1879_run0 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram1879_left : Option (Grid 12) := box27686_28_gram1879_leftRows.map Grid.ofRows
private theorem box27686_28_gram1879_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1879_run0 0 0 1 7 (-39887057426491) false = box27686_28_gram1879_left := by decide +kernel

private def box27686_28_gram1879_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1879_run0 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram1879_right : Option (Grid 12) := box27686_28_gram1879_rightRows.map Grid.ofRows
private theorem box27686_28_gram1879_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1879_run0 0 0 1 7 (-39887057426491) true = box27686_28_gram1879_right := by decide +kernel

private def box27686_28_gram1880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1879_left.bind (run row27686Orientation.signs 6 0xa273507387a175a1a4713271))).map Grid.toRows)
private def box27686_28_gram1880_run0 : Option (Grid 12) := box27686_28_gram1880_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1880_run0_eq : (box27686_28_gram1879_left.bind (run row27686Orientation.signs 6 0xa273507387a175a1a4713271)) = box27686_28_gram1880_run0 := by decide +kernel

private theorem box27686_28_gram1880_run : box27686_28_gram1879_left.bind (run row27686Orientation.signs 6 0xa273507387a175a1a4713271) = box27686_28_gram1880_run0 :=
  box27686_28_gram1880_run0_eq

private def box27686_28_gram1880_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1880_run0 0 0 3 7 (109169274574467) false).map Grid.toRows)
private def box27686_28_gram1880_left : Option (Grid 12) := box27686_28_gram1880_leftRows.map Grid.ofRows
private theorem box27686_28_gram1880_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1880_run0 0 0 3 7 (109169274574467) false = box27686_28_gram1880_left := by decide +kernel

private def box27686_28_gram1880_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1880_run0 0 0 3 7 (109169274574467) true).map Grid.toRows)
private def box27686_28_gram1880_right : Option (Grid 12) := box27686_28_gram1880_rightRows.map Grid.ofRows
private theorem box27686_28_gram1880_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1880_run0 0 0 3 7 (109169274574467) true = box27686_28_gram1880_right := by decide +kernel

private def box27686_28_gram1881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1880_left.bind (run row27686Orientation.signs 14 0xa27184a021a08490a27121a0327021308573a0738073a072a3717031))).map Grid.toRows)
private def box27686_28_gram1881_run0 : Option (Grid 12) := box27686_28_gram1881_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1881_run0_eq : (box27686_28_gram1880_left.bind (run row27686Orientation.signs 14 0xa27184a021a08490a27121a0327021308573a0738073a072a3717031)) = box27686_28_gram1881_run0 := by decide +kernel

private theorem box27686_28_gram1881_run : box27686_28_gram1880_left.bind (run row27686Orientation.signs 14 0xa27184a021a08490a27121a0327021308573a0738073a072a3717031) = box27686_28_gram1881_run0 :=
  box27686_28_gram1881_run0_eq

private def box27686_28_gram1881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1881_run0 0 0 1 10 (102052188505405) false).map Grid.toRows)
private def box27686_28_gram1881_left : Option (Grid 12) := box27686_28_gram1881_leftRows.map Grid.ofRows
private theorem box27686_28_gram1881_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1881_run0 0 0 1 10 (102052188505405) false = box27686_28_gram1881_left := by decide +kernel

private def box27686_28_gram1881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1881_run0 0 0 1 10 (102052188505405) true).map Grid.toRows)
private def box27686_28_gram1881_right : Option (Grid 12) := box27686_28_gram1881_rightRows.map Grid.ofRows
private theorem box27686_28_gram1881_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1881_run0 0 0 1 10 (102052188505405) true = box27686_28_gram1881_right := by decide +kernel

private def box27686_28_gram1882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1881_left.bind (run row27686Orientation.signs 18 0x21a063727653637252a15371a271403121a0984043a78173a07387a175a1a371a27121a0))).map Grid.toRows)
private def box27686_28_gram1882_run0 : Option (Grid 12) := box27686_28_gram1882_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1882_run0_eq : (box27686_28_gram1881_left.bind (run row27686Orientation.signs 18 0x21a063727653637252a15371a271403121a0984043a78173a07387a175a1a371a27121a0)) = box27686_28_gram1882_run0 := by decide +kernel

private theorem box27686_28_gram1882_run : box27686_28_gram1881_left.bind (run row27686Orientation.signs 18 0x21a063727653637252a15371a271403121a0984043a78173a07387a175a1a371a27121a0) = box27686_28_gram1882_run0 :=
  box27686_28_gram1882_run0_eq

private def box27686_28_gram1882_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1882_run0 0 0 1 7 (-45441405010381) false).map Grid.toRows)
private def box27686_28_gram1882_left : Option (Grid 12) := box27686_28_gram1882_leftRows.map Grid.ofRows
private theorem box27686_28_gram1882_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1882_run0 0 0 1 7 (-45441405010381) false = box27686_28_gram1882_left := by decide +kernel

private def box27686_28_gram1882_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1882_run0 0 0 1 7 (-45441405010381) true).map Grid.toRows)
private def box27686_28_gram1882_right : Option (Grid 12) := box27686_28_gram1882_rightRows.map Grid.ofRows
private theorem box27686_28_gram1882_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1882_run0 0 0 1 7 (-45441405010381) true = box27686_28_gram1882_right := by decide +kernel

private def box27686_28_gram1883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1882_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967586756375978385739753984387a185a1957153719541762184a021a043a761a5a675819397838173a0738073a6539143a072635287a175a154a1a471a37153714371a271527132717031))).map Grid.toRows)
private def box27686_28_gram1883_run0 : Option (Grid 12) := box27686_28_gram1883_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1883_run0_eq : (box27686_28_gram1882_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967586756375978385739753984387a185a1957153719541762184a021a043a761a5a675819397838173a0738073a6539143a072635287a175a154a1a471a37153714371a271527132717031)) = box27686_28_gram1883_run0 := by decide +kernel

private def box27686_28_gram1883_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1883_run0.bind (run row27686Orientation.signs 10 0x63b996b8b39898b6967586756375978385739753))).map Grid.toRows)
private def box27686_28_gram1883_run32 : Option (Grid 12) := box27686_28_gram1883_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1883_run32_eq : (box27686_28_gram1883_run0.bind (run row27686Orientation.signs 10 0x63b996b8b39898b6967586756375978385739753)) = box27686_28_gram1883_run32 := by decide +kernel

private theorem box27686_28_gram1883_run : box27686_28_gram1882_left.bind (run row27686Orientation.signs 42 0x63b996b8b39898b6967586756375978385739753984387a185a1957153719541762184a021a043a761a5a675819397838173a0738073a6539143a072635287a175a154a1a471a37153714371a271527132717031) = box27686_28_gram1883_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x63b996b8b39898b6967586756375978385739753984387a185a1957153719541762184a021a043a761a5a675819397838173a0738073a6539143a072635287a175a154a1a471a37153714371a271527132717031 box27686_28_gram1883_run0_eq (box27686_28_gram1883_run32_eq)

def box27686_28_gram1883 : Tree 12 := .close 42 0x63b996b8b39898b6967586756375978385739753984387a185a1957153719541762184a021a043a761a5a675819397838173a0738073a6539143a072635287a175a154a1a471a37153714371a271527132717031
private theorem box27686_28_gram1883_checked : box27686_28_gram1883.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1882_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1883_run (by decide +kernel)

private def box27686_28_gram1884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1882_right.bind (run row27686Orientation.signs 32 0x64a06490a680968064808640a62086b960a996b8967584939783867397536453984390436472635252a1647163715371527195414031762184a042a021a03270a94043a761a5a675a073807376539143a0726072615287a175a154a1a471a3714371a27152717031))).map Grid.toRows)
private def box27686_28_gram1884_run0 : Option (Grid 12) := box27686_28_gram1884_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1884_run0_eq : (box27686_28_gram1882_right.bind (run row27686Orientation.signs 32 0x64a06490a680968064808640a62086b960a996b8967584939783867397536453984390436472635252a1647163715371527195414031762184a042a021a03270a94043a761a5a675a073807376539143a0726072615287a175a154a1a471a3714371a27152717031)) = box27686_28_gram1884_run0 := by decide +kernel

private def box27686_28_gram1884_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1884_run0.bind (run row27686Orientation.signs 20 0x64a06490a680968064808640a62086b960a996b89675849397838673975364539843904364726352))).map Grid.toRows)
private def box27686_28_gram1884_run32 : Option (Grid 12) := box27686_28_gram1884_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1884_run32_eq : (box27686_28_gram1884_run0.bind (run row27686Orientation.signs 20 0x64a06490a680968064808640a62086b960a996b89675849397838673975364539843904364726352)) = box27686_28_gram1884_run32 := by decide +kernel

private theorem box27686_28_gram1884_run : box27686_28_gram1882_right.bind (run row27686Orientation.signs 52 0x64a06490a680968064808640a62086b960a996b8967584939783867397536453984390436472635252a1647163715371527195414031762184a042a021a03270a94043a761a5a675a073807376539143a0726072615287a175a154a1a471a3714371a27152717031) = box27686_28_gram1884_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x64a06490a680968064808640a62086b960a996b8967584939783867397536453984390436472635252a1647163715371527195414031762184a042a021a03270a94043a761a5a675a073807376539143a0726072615287a175a154a1a471a3714371a27152717031 box27686_28_gram1884_run0_eq (box27686_28_gram1884_run32_eq)

def box27686_28_gram1884 : Tree 12 := .close 52 0x64a06490a680968064808640a62086b960a996b8967584939783867397536453984390436472635252a1647163715371527195414031762184a042a021a03270a94043a761a5a675a073807376539143a0726072615287a175a154a1a471a3714371a27152717031
private theorem box27686_28_gram1884_checked : box27686_28_gram1884.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1882_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1884_run (by decide +kernel)

def box27686_28_gram1882 : Tree 12 := .split 18 0x21a063727653637252a15371a271403121a0984043a78173a07387a175a1a371a27121a0 1 7 (-45441405010381) box27686_28_gram1883 box27686_28_gram1884
private theorem box27686_28_gram1882_checked : box27686_28_gram1882.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1881_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1882_run box27686_28_gram1882_left_eq box27686_28_gram1882_right_eq box27686_28_gram1883_checked box27686_28_gram1884_checked

private def box27686_28_gram1885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1881_right.bind (run row27686Orientation.signs 32 0x98b696758671762121a086b996b89675867561758621762161a576536372a62161a5a62161a576536372a271a62121a0984076536372615252a19571a271954184a021a084939783857352739843914390435371a271403184a021a08490984043a787a38273a073807387a185a175a154a1a471a371a27121a0))).map Grid.toRows)
private def box27686_28_gram1885_run0 : Option (Grid 12) := box27686_28_gram1885_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1885_run0_eq : (box27686_28_gram1881_right.bind (run row27686Orientation.signs 32 0x98b696758671762121a086b996b89675867561758621762161a576536372a62161a5a62161a576536372a271a62121a0984076536372615252a19571a271954184a021a084939783857352739843914390435371a271403184a021a08490984043a787a38273a073807387a185a175a154a1a471a371a27121a0)) = box27686_28_gram1885_run0 := by decide +kernel

private def box27686_28_gram1885_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1885_run0.bind (run row27686Orientation.signs 29 0x98b696758671762121a086b996b89675867561758621762161a576536372a62161a5a62161a576536372a271a62121a0984076536372615252a1))).map Grid.toRows)
private def box27686_28_gram1885_run32 : Option (Grid 12) := box27686_28_gram1885_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1885_run32_eq : (box27686_28_gram1885_run0.bind (run row27686Orientation.signs 29 0x98b696758671762121a086b996b89675867561758621762161a576536372a62161a5a62161a576536372a271a62121a0984076536372615252a1)) = box27686_28_gram1885_run32 := by decide +kernel

private theorem box27686_28_gram1885_run : box27686_28_gram1881_right.bind (run row27686Orientation.signs 61 0x98b696758671762121a086b996b89675867561758621762161a576536372a62161a5a62161a576536372a271a62121a0984076536372615252a19571a271954184a021a084939783857352739843914390435371a271403184a021a08490984043a787a38273a073807387a185a175a154a1a471a371a27121a0) = box27686_28_gram1885_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x98b696758671762121a086b996b89675867561758621762161a576536372a62161a5a62161a576536372a271a62121a0984076536372615252a19571a271954184a021a084939783857352739843914390435371a271403184a021a08490984043a787a38273a073807387a185a175a154a1a471a371a27121a0 box27686_28_gram1885_run0_eq (box27686_28_gram1885_run32_eq)

def box27686_28_gram1885 : Tree 12 := .close 61 0x98b696758671762121a086b996b89675867561758621762161a576536372a62161a5a62161a576536372a271a62121a0984076536372615252a19571a271954184a021a084939783857352739843914390435371a271403184a021a08490984043a787a38273a073807387a185a175a154a1a471a371a27121a0
private theorem box27686_28_gram1885_checked : box27686_28_gram1885.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1881_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1885_run (by decide +kernel)

def box27686_28_gram1881 : Tree 12 := .split 14 0xa27184a021a08490a27121a0327021308573a0738073a072a3717031 1 10 (102052188505405) box27686_28_gram1882 box27686_28_gram1885
private theorem box27686_28_gram1881_checked : box27686_28_gram1881.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1880_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1881_run box27686_28_gram1881_left_eq box27686_28_gram1881_right_eq box27686_28_gram1882_checked box27686_28_gram1885_checked

private def box27686_28_gram1886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1880_right.bind (run row27686Orientation.signs 12 0x765363722130765391436372403132705371437132717031))).map Grid.toRows)
private def box27686_28_gram1886_run0 : Option (Grid 12) := box27686_28_gram1886_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1886_run0_eq : (box27686_28_gram1880_right.bind (run row27686Orientation.signs 12 0x765363722130765391436372403132705371437132717031)) = box27686_28_gram1886_run0 := by decide +kernel

private theorem box27686_28_gram1886_run : box27686_28_gram1880_right.bind (run row27686Orientation.signs 12 0x765363722130765391436372403132705371437132717031) = box27686_28_gram1886_run0 :=
  box27686_28_gram1886_run0_eq

private def box27686_28_gram1886_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1886_run0 0 0 1 10 (102052188505405) false).map Grid.toRows)
private def box27686_28_gram1886_left : Option (Grid 12) := box27686_28_gram1886_leftRows.map Grid.ofRows
private theorem box27686_28_gram1886_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1886_run0 0 0 1 10 (102052188505405) false = box27686_28_gram1886_left := by decide +kernel

private def box27686_28_gram1886_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1886_run0 0 0 1 10 (102052188505405) true).map Grid.toRows)
private def box27686_28_gram1886_right : Option (Grid 12) := box27686_28_gram1886_rightRows.map Grid.ofRows
private theorem box27686_28_gram1886_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1886_run0 0 0 1 10 (102052188505405) true = box27686_28_gram1886_right := by decide +kernel

private def box27686_28_gram1887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1886_left.bind (run row27686Orientation.signs 32 0x856252718261862186b996b89675867561759783827385a1957185418621762182a021a0849098408173807397537653914390436372615287a152a15371a27152719541403184a021a043a78173a073807387a175a154a1a471a371a271a051))).map Grid.toRows)
private def box27686_28_gram1887_run0 : Option (Grid 12) := box27686_28_gram1887_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1887_run0_eq : (box27686_28_gram1886_left.bind (run row27686Orientation.signs 32 0x856252718261862186b996b89675867561759783827385a1957185418621762182a021a0849098408173807397537653914390436372615287a152a15371a27152719541403184a021a043a78173a073807387a175a154a1a471a371a271a051)) = box27686_28_gram1887_run0 := by decide +kernel

private def box27686_28_gram1887_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1887_run0.bind (run row27686Orientation.signs 16 0x856252718261862186b996b89675867561759783827385a19571854186217621))).map Grid.toRows)
private def box27686_28_gram1887_run32 : Option (Grid 12) := box27686_28_gram1887_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1887_run32_eq : (box27686_28_gram1887_run0.bind (run row27686Orientation.signs 16 0x856252718261862186b996b89675867561759783827385a19571854186217621)) = box27686_28_gram1887_run32 := by decide +kernel

private theorem box27686_28_gram1887_run : box27686_28_gram1886_left.bind (run row27686Orientation.signs 48 0x856252718261862186b996b89675867561759783827385a1957185418621762182a021a0849098408173807397537653914390436372615287a152a15371a27152719541403184a021a043a78173a073807387a175a154a1a471a371a271a051) = box27686_28_gram1887_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x856252718261862186b996b89675867561759783827385a1957185418621762182a021a0849098408173807397537653914390436372615287a152a15371a27152719541403184a021a043a78173a073807387a175a154a1a471a371a271a051 box27686_28_gram1887_run0_eq (box27686_28_gram1887_run32_eq)

def box27686_28_gram1887 : Tree 12 := .close 48 0x856252718261862186b996b89675867561759783827385a1957185418621762182a021a0849098408173807397537653914390436372615287a152a15371a27152719541403184a021a043a78173a073807387a175a154a1a471a371a271a051
private theorem box27686_28_gram1887_checked : box27686_28_gram1887.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1886_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1887_run (by decide +kernel)

private def box27686_28_gram1888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1886_right.bind (run row27686Orientation.signs 32 0x98b69675978387a186717621984086b996b896758675617585738621762182a021a0849098409753765390436372615252a15371a2715271954184a021a087a3a07380737653637275a154a1a471a371a271a051))).map Grid.toRows)
private def box27686_28_gram1888_run0 : Option (Grid 12) := box27686_28_gram1888_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1888_run0_eq : (box27686_28_gram1886_right.bind (run row27686Orientation.signs 32 0x98b69675978387a186717621984086b996b896758675617585738621762182a021a0849098409753765390436372615252a15371a2715271954184a021a087a3a07380737653637275a154a1a471a371a271a051)) = box27686_28_gram1888_run0 := by decide +kernel

private def box27686_28_gram1888_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1888_run0.bind (run row27686Orientation.signs 10 0x98b69675978387a186717621984086b996b89675))).map Grid.toRows)
private def box27686_28_gram1888_run32 : Option (Grid 12) := box27686_28_gram1888_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1888_run32_eq : (box27686_28_gram1888_run0.bind (run row27686Orientation.signs 10 0x98b69675978387a186717621984086b996b89675)) = box27686_28_gram1888_run32 := by decide +kernel

private theorem box27686_28_gram1888_run : box27686_28_gram1886_right.bind (run row27686Orientation.signs 42 0x98b69675978387a186717621984086b996b896758675617585738621762182a021a0849098409753765390436372615252a15371a2715271954184a021a087a3a07380737653637275a154a1a471a371a271a051) = box27686_28_gram1888_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x98b69675978387a186717621984086b996b896758675617585738621762182a021a0849098409753765390436372615252a15371a2715271954184a021a087a3a07380737653637275a154a1a471a371a271a051 box27686_28_gram1888_run0_eq (box27686_28_gram1888_run32_eq)

def box27686_28_gram1888 : Tree 12 := .close 42 0x98b69675978387a186717621984086b996b896758675617585738621762182a021a0849098409753765390436372615252a15371a2715271954184a021a087a3a07380737653637275a154a1a471a371a271a051
private theorem box27686_28_gram1888_checked : box27686_28_gram1888.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1886_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1888_run (by decide +kernel)

def box27686_28_gram1886 : Tree 12 := .split 12 0x765363722130765391436372403132705371437132717031 1 10 (102052188505405) box27686_28_gram1887 box27686_28_gram1888
private theorem box27686_28_gram1886_checked : box27686_28_gram1886.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1880_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1886_run box27686_28_gram1886_left_eq box27686_28_gram1886_right_eq box27686_28_gram1887_checked box27686_28_gram1888_checked

def box27686_28_gram1880 : Tree 12 := .split 6 0xa273507387a175a1a4713271 3 7 (109169274574467) box27686_28_gram1881 box27686_28_gram1886
private theorem box27686_28_gram1880_checked : box27686_28_gram1880.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1879_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1880_run box27686_28_gram1880_left_eq box27686_28_gram1880_right_eq box27686_28_gram1881_checked box27686_28_gram1886_checked

private def box27686_28_gram1889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1879_right.bind (run row27686Orientation.signs 2 0x507375a1))).map Grid.toRows)
private def box27686_28_gram1889_run0 : Option (Grid 12) := box27686_28_gram1889_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1889_run0_eq : (box27686_28_gram1879_right.bind (run row27686Orientation.signs 2 0x507375a1)) = box27686_28_gram1889_run0 := by decide +kernel

private theorem box27686_28_gram1889_run : box27686_28_gram1879_right.bind (run row27686Orientation.signs 2 0x507375a1) = box27686_28_gram1889_run0 :=
  box27686_28_gram1889_run0_eq

private def box27686_28_gram1889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1889_run0 0 0 3 7 (109169274574467) false).map Grid.toRows)
private def box27686_28_gram1889_left : Option (Grid 12) := box27686_28_gram1889_leftRows.map Grid.ofRows
private theorem box27686_28_gram1889_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1889_run0 0 0 3 7 (109169274574467) false = box27686_28_gram1889_left := by decide +kernel

private def box27686_28_gram1889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1889_run0 0 0 3 7 (109169274574467) true).map Grid.toRows)
private def box27686_28_gram1889_right : Option (Grid 12) := box27686_28_gram1889_rightRows.map Grid.ofRows
private theorem box27686_28_gram1889_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1889_run0 0 0 3 7 (109169274574467) true = box27686_28_gram1889_right := by decide +kernel

private def box27686_28_gram1890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1889_left.bind (run row27686Orientation.signs 7 0x3270213032a7a273a37153717031))).map Grid.toRows)
private def box27686_28_gram1890_run0 : Option (Grid 12) := box27686_28_gram1890_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1890_run0_eq : (box27686_28_gram1889_left.bind (run row27686Orientation.signs 7 0x3270213032a7a273a37153717031)) = box27686_28_gram1890_run0 := by decide +kernel

private theorem box27686_28_gram1890_run : box27686_28_gram1889_left.bind (run row27686Orientation.signs 7 0x3270213032a7a273a37153717031) = box27686_28_gram1890_run0 :=
  box27686_28_gram1890_run0_eq

private def box27686_28_gram1890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1890_run0 0 0 1 10 (102052188505405) false).map Grid.toRows)
private def box27686_28_gram1890_left : Option (Grid 12) := box27686_28_gram1890_leftRows.map Grid.ofRows
private theorem box27686_28_gram1890_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1890_run0 0 0 1 10 (102052188505405) false = box27686_28_gram1890_left := by decide +kernel

private def box27686_28_gram1890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1890_run0 0 0 1 10 (102052188505405) true).map Grid.toRows)
private def box27686_28_gram1890_right : Option (Grid 12) := box27686_28_gram1890_rightRows.map Grid.ofRows
private theorem box27686_28_gram1890_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1890_run0 0 0 1 10 (102052188505405) true = box27686_28_gram1890_right := by decide +kernel

private def box27686_28_gram1891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1890_left.bind (run row27686Orientation.signs 26 0x637276536372765363727653637276536372954121a0914352735371a271405121a0983043a7a073807387a175a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram1891_run0 : Option (Grid 12) := box27686_28_gram1891_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1891_run0_eq : (box27686_28_gram1890_left.bind (run row27686Orientation.signs 26 0x637276536372765363727653637276536372954121a0914352735371a271405121a0983043a7a073807387a175a154a1a471a371)) = box27686_28_gram1891_run0 := by decide +kernel

private theorem box27686_28_gram1891_run : box27686_28_gram1890_left.bind (run row27686Orientation.signs 26 0x637276536372765363727653637276536372954121a0914352735371a271405121a0983043a7a073807387a175a154a1a471a371) = box27686_28_gram1891_run0 :=
  box27686_28_gram1891_run0_eq

private def box27686_28_gram1891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1891_run0 0 0 1 7 (-34332709842601) false).map Grid.toRows)
private def box27686_28_gram1891_left : Option (Grid 12) := box27686_28_gram1891_leftRows.map Grid.ofRows
private theorem box27686_28_gram1891_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1891_run0 0 0 1 7 (-34332709842601) false = box27686_28_gram1891_left := by decide +kernel

private def box27686_28_gram1891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1891_run0 0 0 1 7 (-34332709842601) true).map Grid.toRows)
private def box27686_28_gram1891_right : Option (Grid 12) := box27686_28_gram1891_rightRows.map Grid.ofRows
private theorem box27686_28_gram1891_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1891_run0 0 0 1 7 (-34332709842601) true = box27686_28_gram1891_right := by decide +kernel

private def box27686_28_gram1892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1891_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597838673857398436371537143719541762184a021a043a761a5a67587a3a0738073a653a072635275a1a4715471a3715371a2717031))).map Grid.toRows)
private def box27686_28_gram1892_run0 : Option (Grid 12) := box27686_28_gram1892_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1892_run0_eq : (box27686_28_gram1891_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597838673857398436371537143719541762184a021a043a761a5a67587a3a0738073a653a072635275a1a4715471a3715371a2717031)) = box27686_28_gram1892_run0 := by decide +kernel

private theorem box27686_28_gram1892_run : box27686_28_gram1891_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597838673857398436371537143719541762184a021a043a761a5a67587a3a0738073a653a072635275a1a4715471a3715371a2717031) = box27686_28_gram1892_run0 :=
  box27686_28_gram1892_run0_eq

def box27686_28_gram1892 : Tree 12 := .close 32 0x86b996b898b69675867597838673857398436371537143719541762184a021a043a761a5a67587a3a0738073a653a072635275a1a4715471a3715371a2717031
private theorem box27686_28_gram1892_checked : box27686_28_gram1892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1891_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1892_run (by decide +kernel)

private def box27686_28_gram1893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1891_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b896758675617598a3857381738073a971867195715371762121a021a761a5617587a3a983a0739753a6539143a0726072635275a1a37153714371a27197417031))).map Grid.toRows)
private def box27686_28_gram1893_run0 : Option (Grid 12) := box27686_28_gram1893_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1893_run0_eq : (box27686_28_gram1891_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b896758675617598a3857381738073a971867195715371762121a021a761a5617587a3a983a0739753a6539143a0726072635275a1a37153714371a27197417031)) = box27686_28_gram1893_run0 := by decide +kernel

private def box27686_28_gram1893_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1893_run0.bind (run row27686Orientation.signs 5 0x70627681608186b996b8))).map Grid.toRows)
private def box27686_28_gram1893_run32 : Option (Grid 12) := box27686_28_gram1893_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1893_run32_eq : (box27686_28_gram1893_run0.bind (run row27686Orientation.signs 5 0x70627681608186b996b8)) = box27686_28_gram1893_run32 := by decide +kernel

private theorem box27686_28_gram1893_run : box27686_28_gram1891_right.bind (run row27686Orientation.signs 37 0x70627681608186b996b896758675617598a3857381738073a971867195715371762121a021a761a5617587a3a983a0739753a6539143a0726072635275a1a37153714371a27197417031) = box27686_28_gram1893_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x70627681608186b996b896758675617598a3857381738073a971867195715371762121a021a761a5617587a3a983a0739753a6539143a0726072635275a1a37153714371a27197417031 box27686_28_gram1893_run0_eq (box27686_28_gram1893_run32_eq)

def box27686_28_gram1893 : Tree 12 := .close 37 0x70627681608186b996b896758675617598a3857381738073a971867195715371762121a021a761a5617587a3a983a0739753a6539143a0726072635275a1a37153714371a27197417031
private theorem box27686_28_gram1893_checked : box27686_28_gram1893.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1891_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1893_run (by decide +kernel)

def box27686_28_gram1891 : Tree 12 := .split 26 0x637276536372765363727653637276536372954121a0914352735371a271405121a0983043a7a073807387a175a154a1a471a371 1 7 (-34332709842601) box27686_28_gram1892 box27686_28_gram1893
private theorem box27686_28_gram1891_checked : box27686_28_gram1891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1890_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1891_run box27686_28_gram1891_left_eq box27686_28_gram1891_right_eq box27686_28_gram1892_checked box27686_28_gram1893_checked

private def box27686_28_gram1894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1890_right.bind (run row27686Orientation.signs 32 0x826186b996b898b696756175867176216175762161a59753a65376536352954198308273527380739143637252a15371213043a732a787a37653637275a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram1894_run0 : Option (Grid 12) := box27686_28_gram1894_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1894_run0_eq : (box27686_28_gram1890_right.bind (run row27686Orientation.signs 32 0x826186b996b898b696756175867176216175762161a59753a65376536352954198308273527380739143637252a15371213043a732a787a37653637275a154a1a471a371)) = box27686_28_gram1894_run0 := by decide +kernel

private def box27686_28_gram1894_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1894_run0.bind (run row27686Orientation.signs 2 0x826186b9))).map Grid.toRows)
private def box27686_28_gram1894_run32 : Option (Grid 12) := box27686_28_gram1894_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1894_run32_eq : (box27686_28_gram1894_run0.bind (run row27686Orientation.signs 2 0x826186b9)) = box27686_28_gram1894_run32 := by decide +kernel

private theorem box27686_28_gram1894_run : box27686_28_gram1890_right.bind (run row27686Orientation.signs 34 0x826186b996b898b696756175867176216175762161a59753a65376536352954198308273527380739143637252a15371213043a732a787a37653637275a154a1a471a371) = box27686_28_gram1894_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x826186b996b898b696756175867176216175762161a59753a65376536352954198308273527380739143637252a15371213043a732a787a37653637275a154a1a471a371 box27686_28_gram1894_run0_eq (box27686_28_gram1894_run32_eq)

def box27686_28_gram1894 : Tree 12 := .close 34 0x826186b996b898b696756175867176216175762161a59753a65376536352954198308273527380739143637252a15371213043a732a787a37653637275a154a1a471a371
private theorem box27686_28_gram1894_checked : box27686_28_gram1894.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1890_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1894_run (by decide +kernel)

def box27686_28_gram1890 : Tree 12 := .split 7 0x3270213032a7a273a37153717031 1 10 (102052188505405) box27686_28_gram1891 box27686_28_gram1894
private theorem box27686_28_gram1890_checked : box27686_28_gram1890.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1889_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1890_run box27686_28_gram1890_left_eq box27686_28_gram1890_right_eq box27686_28_gram1891_checked box27686_28_gram1894_checked

private def box27686_28_gram1895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1889_right.bind (run row27686Orientation.signs 12 0x63206021213061203270213032a76072a371637153717031))).map Grid.toRows)
private def box27686_28_gram1895_run0 : Option (Grid 12) := box27686_28_gram1895_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1895_run0_eq : (box27686_28_gram1889_right.bind (run row27686Orientation.signs 12 0x63206021213061203270213032a76072a371637153717031)) = box27686_28_gram1895_run0 := by decide +kernel

private theorem box27686_28_gram1895_run : box27686_28_gram1889_right.bind (run row27686Orientation.signs 12 0x63206021213061203270213032a76072a371637153717031) = box27686_28_gram1895_run0 :=
  box27686_28_gram1895_run0_eq

private def box27686_28_gram1895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1895_run0 0 0 1 10 (102052188505405) false).map Grid.toRows)
private def box27686_28_gram1895_left : Option (Grid 12) := box27686_28_gram1895_leftRows.map Grid.ofRows
private theorem box27686_28_gram1895_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1895_run0 0 0 1 10 (102052188505405) false = box27686_28_gram1895_left := by decide +kernel

private def box27686_28_gram1895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1895_run0 0 0 1 10 (102052188505405) true).map Grid.toRows)
private def box27686_28_gram1895_right : Option (Grid 12) := box27686_28_gram1895_rightRows.map Grid.ofRows
private theorem box27686_28_gram1895_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1895_run0 0 0 1 10 (102052188505405) true = box27686_28_gram1895_right := by decide +kernel

private def box27686_28_gram1896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1895_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675867195717621983096b88675617597838673762161a5765391439043635287a185a1a62163726152857352738173765363725371983043a78073765387a175a152a1a471a371a271))).map Grid.toRows)
private def box27686_28_gram1896_run0 : Option (Grid 12) := box27686_28_gram1896_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1896_run0_eq : (box27686_28_gram1895_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675867195717621983096b88675617597838673762161a5765391439043635287a185a1a62163726152857352738173765363725371983043a78073765387a175a152a1a471a371a271)) = box27686_28_gram1896_run0 := by decide +kernel

private def box27686_28_gram1896_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1896_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696758671957176219830))).map Grid.toRows)
private def box27686_28_gram1896_run32 : Option (Grid 12) := box27686_28_gram1896_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1896_run32_eq : (box27686_28_gram1896_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696758671957176219830)) = box27686_28_gram1896_run32 := by decide +kernel

private theorem box27686_28_gram1896_run : box27686_28_gram1895_left.bind (run row27686Orientation.signs 40 0x86b996b898b69675867195717621983096b88675617597838673762161a5765391439043635287a185a1a62163726152857352738173765363725371983043a78073765387a175a152a1a471a371a271) = box27686_28_gram1896_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x86b996b898b69675867195717621983096b88675617597838673762161a5765391439043635287a185a1a62163726152857352738173765363725371983043a78073765387a175a152a1a471a371a271 box27686_28_gram1896_run0_eq (box27686_28_gram1896_run32_eq)

def box27686_28_gram1896 : Tree 12 := .close 40 0x86b996b898b69675867195717621983096b88675617597838673762161a5765391439043635287a185a1a62163726152857352738173765363725371983043a78073765387a175a152a1a471a371a271
private theorem box27686_28_gram1896_checked : box27686_28_gram1896.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1895_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1896_run (by decide +kernel)

private def box27686_28_gram1897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1895_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637597538671974195417621983096b88675617586739143904376214390983021a78573807376539043615252a15371a27152714051213043a732a787a375a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram1897_run0 : Option (Grid 12) := box27686_28_gram1897_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1897_run0_eq : (box27686_28_gram1895_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637597538671974195417621983096b88675617586739143904376214390983021a78573807376539043615252a15371a27152714051213043a732a787a375a154a1a471a371)) = box27686_28_gram1897_run0 := by decide +kernel

private def box27686_28_gram1897_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1897_run0.bind (run row27686Orientation.signs 8 0x63b996b8b39898b69675637597538671))).map Grid.toRows)
private def box27686_28_gram1897_run32 : Option (Grid 12) := box27686_28_gram1897_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1897_run32_eq : (box27686_28_gram1897_run0.bind (run row27686Orientation.signs 8 0x63b996b8b39898b69675637597538671)) = box27686_28_gram1897_run32 := by decide +kernel

private theorem box27686_28_gram1897_run : box27686_28_gram1895_right.bind (run row27686Orientation.signs 40 0x63b996b8b39898b69675637597538671974195417621983096b88675617586739143904376214390983021a78573807376539043615252a15371a27152714051213043a732a787a375a154a1a471a371) = box27686_28_gram1897_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x63b996b8b39898b69675637597538671974195417621983096b88675617586739143904376214390983021a78573807376539043615252a15371a27152714051213043a732a787a375a154a1a471a371 box27686_28_gram1897_run0_eq (box27686_28_gram1897_run32_eq)

def box27686_28_gram1897 : Tree 12 := .close 40 0x63b996b8b39898b69675637597538671974195417621983096b88675617586739143904376214390983021a78573807376539043615252a15371a27152714051213043a732a787a375a154a1a471a371
private theorem box27686_28_gram1897_checked : box27686_28_gram1897.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1895_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1897_run (by decide +kernel)

def box27686_28_gram1895 : Tree 12 := .split 12 0x63206021213061203270213032a76072a371637153717031 1 10 (102052188505405) box27686_28_gram1896 box27686_28_gram1897
private theorem box27686_28_gram1895_checked : box27686_28_gram1895.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1889_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1895_run box27686_28_gram1895_left_eq box27686_28_gram1895_right_eq box27686_28_gram1896_checked box27686_28_gram1897_checked

def box27686_28_gram1889 : Tree 12 := .split 2 0x507375a1 3 7 (109169274574467) box27686_28_gram1890 box27686_28_gram1895
private theorem box27686_28_gram1889_checked : box27686_28_gram1889.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1879_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1889_run box27686_28_gram1889_left_eq box27686_28_gram1889_right_eq box27686_28_gram1890_checked box27686_28_gram1895_checked

def box27686_28_gram1879 : Tree 12 := .split 2 0x87a3a371 1 7 (-39887057426491) box27686_28_gram1880 box27686_28_gram1889
theorem box27686_28_gram1879_checked : box27686_28_gram1879.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1878_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1879_run box27686_28_gram1879_left_eq box27686_28_gram1879_right_eq box27686_28_gram1880_checked box27686_28_gram1889_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
