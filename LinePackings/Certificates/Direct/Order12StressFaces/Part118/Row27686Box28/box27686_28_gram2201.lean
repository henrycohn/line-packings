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
private def box27686_28_gram2201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2200_left.bind (run row27686Orientation.signs 4 0x9140403143a754a1))).map Grid.toRows)
private def box27686_28_gram2201_run0 : Option (Grid 12) := box27686_28_gram2201_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2201_run0_eq : (box27686_28_gram2200_left.bind (run row27686Orientation.signs 4 0x9140403143a754a1)) = box27686_28_gram2201_run0 := by decide +kernel

private theorem box27686_28_gram2201_run : box27686_28_gram2200_left.bind (run row27686Orientation.signs 4 0x9140403143a754a1) = box27686_28_gram2201_run0 :=
  box27686_28_gram2201_run0_eq

private def box27686_28_gram2201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2201_run0 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram2201_left : Option (Grid 12) := box27686_28_gram2201_leftRows.map Grid.ofRows
private theorem box27686_28_gram2201_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2201_run0 0 0 1 7 (-39887057426491) false = box27686_28_gram2201_left := by decide +kernel

private def box27686_28_gram2201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2201_run0 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram2201_right : Option (Grid 12) := box27686_28_gram2201_rightRows.map Grid.ofRows
private theorem box27686_28_gram2201_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2201_run0 0 0 1 7 (-39887057426491) true = box27686_28_gram2201_right := by decide +kernel

private theorem box27686_28_gram2202_run : box27686_28_gram2201_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2201_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2201_left

private def box27686_28_gram2202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2201_left 0 0 3 7 (26836568162469) false).map Grid.toRows)
private def box27686_28_gram2202_left : Option (Grid 12) := box27686_28_gram2202_leftRows.map Grid.ofRows
private theorem box27686_28_gram2202_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2201_left 0 0 3 7 (26836568162469) false = box27686_28_gram2202_left := by decide +kernel

private def box27686_28_gram2202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2201_left 0 0 3 7 (26836568162469) true).map Grid.toRows)
private def box27686_28_gram2202_right : Option (Grid 12) := box27686_28_gram2202_rightRows.map Grid.ofRows
private theorem box27686_28_gram2202_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2201_left 0 0 3 7 (26836568162469) true = box27686_28_gram2202_right := by decide +kernel

private def box27686_28_gram2203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2202_left.bind (run row27686Orientation.signs 32 0x763263212130321061a5a273827381732173703287a1a6212130321061a5a2732173a6212130321061a5217391434031a6212130321043a787a3a2732173a37143717031))).map Grid.toRows)
private def box27686_28_gram2203_run0 : Option (Grid 12) := box27686_28_gram2203_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2203_run0_eq : (box27686_28_gram2202_left.bind (run row27686Orientation.signs 32 0x763263212130321061a5a273827381732173703287a1a6212130321061a5a2732173a6212130321061a5217391434031a6212130321043a787a3a2732173a37143717031)) = box27686_28_gram2203_run0 := by decide +kernel

private def box27686_28_gram2203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2203_run0.bind (run row27686Orientation.signs 2 0x76326321))).map Grid.toRows)
private def box27686_28_gram2203_run32 : Option (Grid 12) := box27686_28_gram2203_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2203_run32_eq : (box27686_28_gram2203_run0.bind (run row27686Orientation.signs 2 0x76326321)) = box27686_28_gram2203_run32 := by decide +kernel

private theorem box27686_28_gram2203_run : box27686_28_gram2202_left.bind (run row27686Orientation.signs 34 0x763263212130321061a5a273827381732173703287a1a6212130321061a5a2732173a6212130321061a5217391434031a6212130321043a787a3a2732173a37143717031) = box27686_28_gram2203_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x763263212130321061a5a273827381732173703287a1a6212130321061a5a2732173a6212130321061a5217391434031a6212130321043a787a3a2732173a37143717031 box27686_28_gram2203_run0_eq (box27686_28_gram2203_run32_eq)

private def box27686_28_gram2203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2203_run32 0 0 1 10 (124597981196696) false).map Grid.toRows)
private def box27686_28_gram2203_left : Option (Grid 12) := box27686_28_gram2203_leftRows.map Grid.ofRows
private theorem box27686_28_gram2203_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2203_run32 0 0 1 10 (124597981196696) false = box27686_28_gram2203_left := by decide +kernel

private def box27686_28_gram2203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2203_run32 0 0 1 10 (124597981196696) true).map Grid.toRows)
private def box27686_28_gram2203_right : Option (Grid 12) := box27686_28_gram2203_rightRows.map Grid.ofRows
private theorem box27686_28_gram2203_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2203_run32 0 0 1 10 (124597981196696) true = box27686_28_gram2203_right := by decide +kernel

private def box27686_28_gram2204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2203_left.bind (run row27686Orientation.signs 27 0x862186b996b898b661a5817396719731a621862176219840914084a761a587a382a380a3a2738173a073807387a182a1a471a371a621))).map Grid.toRows)
private def box27686_28_gram2204_run0 : Option (Grid 12) := box27686_28_gram2204_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2204_run0_eq : (box27686_28_gram2203_left.bind (run row27686Orientation.signs 27 0x862186b996b898b661a5817396719731a621862176219840914084a761a587a382a380a3a2738173a073807387a182a1a471a371a621)) = box27686_28_gram2204_run0 := by decide +kernel

private theorem box27686_28_gram2204_run : box27686_28_gram2203_left.bind (run row27686Orientation.signs 27 0x862186b996b898b661a5817396719731a621862176219840914084a761a587a382a380a3a2738173a073807387a182a1a471a371a621) = box27686_28_gram2204_run0 :=
  box27686_28_gram2204_run0_eq

def box27686_28_gram2204 : Tree 12 := .close 27 0x862186b996b898b661a5817396719731a621862176219840914084a761a587a382a380a3a2738173a073807387a182a1a471a371a621
private theorem box27686_28_gram2204_checked : box27686_28_gram2204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2203_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2204_run (by decide +kernel)

private def box27686_28_gram2205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2203_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a983a3826352967153718261a6218621a940984086b996b898b661a575a3843296719731a621862176219840914084a761a582a390a38273527381738073914387a1537142314031a621a94043a761a5a97487a3a2738173a07387a175a182a1a471a371))).map Grid.toRows)
private def box27686_28_gram2205_run0 : Option (Grid 12) := box27686_28_gram2205_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2205_run0_eq : (box27686_28_gram2203_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a983a3826352967153718261a6218621a940984086b996b898b661a575a3843296719731a621862176219840914084a761a582a390a38273527381738073914387a1537142314031a621a94043a761a5a97487a3a2738173a07387a175a182a1a471a371)) = box27686_28_gram2205_run0 := by decide +kernel

private def box27686_28_gram2205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2205_run0.bind (run row27686Orientation.signs 21 0x63a996b898b6a983a3826352967153718261a6218621a940984086b996b898b661a575a3843296719731))).map Grid.toRows)
private def box27686_28_gram2205_run32 : Option (Grid 12) := box27686_28_gram2205_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2205_run32_eq : (box27686_28_gram2205_run0.bind (run row27686Orientation.signs 21 0x63a996b898b6a983a3826352967153718261a6218621a940984086b996b898b661a575a3843296719731)) = box27686_28_gram2205_run32 := by decide +kernel

private theorem box27686_28_gram2205_run : box27686_28_gram2203_right.bind (run row27686Orientation.signs 53 0x63a996b898b6a983a3826352967153718261a6218621a940984086b996b898b661a575a3843296719731a621862176219840914084a761a582a390a38273527381738073914387a1537142314031a621a94043a761a5a97487a3a2738173a07387a175a182a1a471a371) = box27686_28_gram2205_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x63a996b898b6a983a3826352967153718261a6218621a940984086b996b898b661a575a3843296719731a621862176219840914084a761a582a390a38273527381738073914387a1537142314031a621a94043a761a5a97487a3a2738173a07387a175a182a1a471a371 box27686_28_gram2205_run0_eq (box27686_28_gram2205_run32_eq)

def box27686_28_gram2205 : Tree 12 := .close 53 0x63a996b898b6a983a3826352967153718261a6218621a940984086b996b898b661a575a3843296719731a621862176219840914084a761a582a390a38273527381738073914387a1537142314031a621a94043a761a5a97487a3a2738173a07387a175a182a1a471a371
private theorem box27686_28_gram2205_checked : box27686_28_gram2205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2203_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2205_run (by decide +kernel)

def box27686_28_gram2203 : Tree 12 := .split 34 0x763263212130321061a5a273827381732173703287a1a6212130321061a5a2732173a6212130321061a5217391434031a6212130321043a787a3a2732173a37143717031 1 10 (124597981196696) box27686_28_gram2204 box27686_28_gram2205
private theorem box27686_28_gram2203_checked : box27686_28_gram2203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2202_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2203_run box27686_28_gram2203_left_eq box27686_28_gram2203_right_eq box27686_28_gram2204_checked box27686_28_gram2205_checked

private def box27686_28_gram2206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2202_right.bind (run row27686Orientation.signs 31 0xa2732130321061a582738173217387a1a621213032108173217387a12130321061a52173914390434031a6212130321043a787a3a2732173a37143717031))).map Grid.toRows)
private def box27686_28_gram2206_run0 : Option (Grid 12) := box27686_28_gram2206_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2206_run0_eq : (box27686_28_gram2202_right.bind (run row27686Orientation.signs 31 0xa2732130321061a582738173217387a1a621213032108173217387a12130321061a52173914390434031a6212130321043a787a3a2732173a37143717031)) = box27686_28_gram2206_run0 := by decide +kernel

private theorem box27686_28_gram2206_run : box27686_28_gram2202_right.bind (run row27686Orientation.signs 31 0xa2732130321061a582738173217387a1a621213032108173217387a12130321061a52173914390434031a6212130321043a787a3a2732173a37143717031) = box27686_28_gram2206_run0 :=
  box27686_28_gram2206_run0_eq

private def box27686_28_gram2206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2206_run0 0 0 1 10 (124597981196696) false).map Grid.toRows)
private def box27686_28_gram2206_left : Option (Grid 12) := box27686_28_gram2206_leftRows.map Grid.ofRows
private theorem box27686_28_gram2206_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2206_run0 0 0 1 10 (124597981196696) false = box27686_28_gram2206_left := by decide +kernel

private def box27686_28_gram2206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2206_run0 0 0 1 10 (124597981196696) true).map Grid.toRows)
private def box27686_28_gram2206_right : Option (Grid 12) := box27686_28_gram2206_rightRows.map Grid.ofRows
private theorem box27686_28_gram2206_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2206_run0 0 0 1 10 (124597981196696) true = box27686_28_gram2206_right := by decide +kernel

private def box27686_28_gram2207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2206_left.bind (run row27686Orientation.signs 23 0x86b996b898b696719731862176219840914084a761a587a382a380a3a2738173a073807387a182a1a471a371a621))).map Grid.toRows)
private def box27686_28_gram2207_run0 : Option (Grid 12) := box27686_28_gram2207_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2207_run0_eq : (box27686_28_gram2206_left.bind (run row27686Orientation.signs 23 0x86b996b898b696719731862176219840914084a761a587a382a380a3a2738173a073807387a182a1a471a371a621)) = box27686_28_gram2207_run0 := by decide +kernel

private theorem box27686_28_gram2207_run : box27686_28_gram2206_left.bind (run row27686Orientation.signs 23 0x86b996b898b696719731862176219840914084a761a587a382a380a3a2738173a073807387a182a1a471a371a621) = box27686_28_gram2207_run0 :=
  box27686_28_gram2207_run0_eq

def box27686_28_gram2207 : Tree 12 := .close 23 0x86b996b898b696719731862176219840914084a761a587a382a380a3a2738173a073807387a182a1a471a371a621
private theorem box27686_28_gram2207_checked : box27686_28_gram2207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2206_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2207_run (by decide +kernel)

private def box27686_28_gram2208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2206_right.bind (run row27686Orientation.signs 32 0x96b898b696719731862176219840914086b996b884a798b661a590a381738073914387a1967197314031a62186217621a9409840914084a743a761a5a97487a382a3a2738173a073807387a182a1a471a371a621))).map Grid.toRows)
private def box27686_28_gram2208_run0 : Option (Grid 12) := box27686_28_gram2208_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2208_run0_eq : (box27686_28_gram2206_right.bind (run row27686Orientation.signs 32 0x96b898b696719731862176219840914086b996b884a798b661a590a381738073914387a1967197314031a62186217621a9409840914084a743a761a5a97487a382a3a2738173a073807387a182a1a471a371a621)) = box27686_28_gram2208_run0 := by decide +kernel

private def box27686_28_gram2208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2208_run0.bind (run row27686Orientation.signs 10 0x96b898b696719731862176219840914086b996b8))).map Grid.toRows)
private def box27686_28_gram2208_run32 : Option (Grid 12) := box27686_28_gram2208_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2208_run32_eq : (box27686_28_gram2208_run0.bind (run row27686Orientation.signs 10 0x96b898b696719731862176219840914086b996b8)) = box27686_28_gram2208_run32 := by decide +kernel

private theorem box27686_28_gram2208_run : box27686_28_gram2206_right.bind (run row27686Orientation.signs 42 0x96b898b696719731862176219840914086b996b884a798b661a590a381738073914387a1967197314031a62186217621a9409840914084a743a761a5a97487a382a3a2738173a073807387a182a1a471a371a621) = box27686_28_gram2208_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x96b898b696719731862176219840914086b996b884a798b661a590a381738073914387a1967197314031a62186217621a9409840914084a743a761a5a97487a382a3a2738173a073807387a182a1a471a371a621 box27686_28_gram2208_run0_eq (box27686_28_gram2208_run32_eq)

def box27686_28_gram2208 : Tree 12 := .close 42 0x96b898b696719731862176219840914086b996b884a798b661a590a381738073914387a1967197314031a62186217621a9409840914084a743a761a5a97487a382a3a2738173a073807387a182a1a471a371a621
private theorem box27686_28_gram2208_checked : box27686_28_gram2208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2206_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2208_run (by decide +kernel)

def box27686_28_gram2206 : Tree 12 := .split 31 0xa2732130321061a582738173217387a1a621213032108173217387a12130321061a52173914390434031a6212130321043a787a3a2732173a37143717031 1 10 (124597981196696) box27686_28_gram2207 box27686_28_gram2208
private theorem box27686_28_gram2206_checked : box27686_28_gram2206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2202_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2206_run box27686_28_gram2206_left_eq box27686_28_gram2206_right_eq box27686_28_gram2207_checked box27686_28_gram2208_checked

def box27686_28_gram2202 : Tree 12 := .split 0 0x0 3 7 (26836568162469) box27686_28_gram2203 box27686_28_gram2206
private theorem box27686_28_gram2202_checked : box27686_28_gram2202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2201_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2202_run box27686_28_gram2202_left_eq box27686_28_gram2202_right_eq box27686_28_gram2203_checked box27686_28_gram2206_checked

private def box27686_28_gram2209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2201_right.bind (run row27686Orientation.signs 25 0x2130321061a5a273a62191402130321061a59574a27321734031a6212130321043a787a3a2732173a4715471a37143719731))).map Grid.toRows)
private def box27686_28_gram2209_run0 : Option (Grid 12) := box27686_28_gram2209_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2209_run0_eq : (box27686_28_gram2201_right.bind (run row27686Orientation.signs 25 0x2130321061a5a273a62191402130321061a59574a27321734031a6212130321043a787a3a2732173a4715471a37143719731)) = box27686_28_gram2209_run0 := by decide +kernel

private theorem box27686_28_gram2209_run : box27686_28_gram2201_right.bind (run row27686Orientation.signs 25 0x2130321061a5a273a62191402130321061a59574a27321734031a6212130321043a787a3a2732173a4715471a37143719731) = box27686_28_gram2209_run0 :=
  box27686_28_gram2209_run0_eq

private def box27686_28_gram2209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2209_run0 0 0 3 7 (26836568162469) false).map Grid.toRows)
private def box27686_28_gram2209_left : Option (Grid 12) := box27686_28_gram2209_leftRows.map Grid.ofRows
private theorem box27686_28_gram2209_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2209_run0 0 0 3 7 (26836568162469) false = box27686_28_gram2209_left := by decide +kernel

private def box27686_28_gram2209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2209_run0 0 0 3 7 (26836568162469) true).map Grid.toRows)
private def box27686_28_gram2209_right : Option (Grid 12) := box27686_28_gram2209_rightRows.map Grid.ofRows
private theorem box27686_28_gram2209_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2209_run0 0 0 3 7 (26836568162469) true = box27686_28_gram2209_right := by decide +kernel

private def box27686_28_gram2210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2209_left.bind (run row27686Orientation.signs 32 0x5362537163b9b376b37575a3b78352737632713287a1b5715371a321632196403210b17664a561a5b79475a390a3a27364715471a3715371a6217621a02160212130321061a56175a97475a3b783a2732173a073975395436072b16271327032a37153719731a6217621))).map Grid.toRows)
private def box27686_28_gram2210_run0 : Option (Grid 12) := box27686_28_gram2210_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2210_run0_eq : (box27686_28_gram2209_left.bind (run row27686Orientation.signs 32 0x5362537163b9b376b37575a3b78352737632713287a1b5715371a321632196403210b17664a561a5b79475a390a3a27364715471a3715371a6217621a02160212130321061a56175a97475a3b783a2732173a073975395436072b16271327032a37153719731a6217621)) = box27686_28_gram2210_run0 := by decide +kernel

private def box27686_28_gram2210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2210_run0.bind (run row27686Orientation.signs 21 0x5362537163b9b376b37575a3b78352737632713287a1b5715371a321632196403210b17664a561a5b794))).map Grid.toRows)
private def box27686_28_gram2210_run32 : Option (Grid 12) := box27686_28_gram2210_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2210_run32_eq : (box27686_28_gram2210_run0.bind (run row27686Orientation.signs 21 0x5362537163b9b376b37575a3b78352737632713287a1b5715371a321632196403210b17664a561a5b794)) = box27686_28_gram2210_run32 := by decide +kernel

private theorem box27686_28_gram2210_run : box27686_28_gram2209_left.bind (run row27686Orientation.signs 53 0x5362537163b9b376b37575a3b78352737632713287a1b5715371a321632196403210b17664a561a5b79475a390a3a27364715471a3715371a6217621a02160212130321061a56175a97475a3b783a2732173a073975395436072b16271327032a37153719731a6217621) = box27686_28_gram2210_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x5362537163b9b376b37575a3b78352737632713287a1b5715371a321632196403210b17664a561a5b79475a390a3a27364715471a3715371a6217621a02160212130321061a56175a97475a3b783a2732173a073975395436072b16271327032a37153719731a6217621 box27686_28_gram2210_run0_eq (box27686_28_gram2210_run32_eq)

def box27686_28_gram2210 : Tree 12 := .close 53 0x5362537163b9b376b37575a3b78352737632713287a1b5715371a321632196403210b17664a561a5b79475a390a3a27364715471a3715371a6217621a02160212130321061a56175a97475a3b783a2732173a073975395436072b16271327032a37153719731a6217621
private theorem box27686_28_gram2210_checked : box27686_28_gram2210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2209_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2210_run (by decide +kernel)

private def box27686_28_gram2211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2209_right.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b283b371b176b193b783b781b381b17661a5b193b781b381a6217621b17661a5b193b381a6217621b17661a5b794b1937632b3819731a621762163219540914021303210b17661a5b17575a390a3a2738273527381732173a0737632703287a1b57153715031a62176216321a02121303210b17661a5b175b794a97475a3b783a27381732173a07397539543b16287a153719731a621762191402130321061a575a3a27381732173914387a153714031a6212130321043a761a587a375a3a2732173a3714371a621))).map Grid.toRows)
private def box27686_28_gram2211_run0 : Option (Grid 12) := box27686_28_gram2211_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2211_run0_eq : (box27686_28_gram2209_right.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b283b371b176b193b783b781b381b17661a5b193b781b381a6217621b17661a5b193b381a6217621b17661a5b794b1937632b3819731a621762163219540914021303210b17661a5b17575a390a3a2738273527381732173a0737632703287a1b57153715031a62176216321a02121303210b17661a5b175b794a97475a3b783a27381732173a07397539543b16287a153719731a621762191402130321061a575a3a27381732173914387a153714031a6212130321043a761a587a375a3a2732173a3714371a621)) = box27686_28_gram2211_run0 := by decide +kernel

private def box27686_28_gram2211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2211_run0.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b283b371b176b193b783b781b381b17661a5b193b781b381a6217621b17661a5b193b381a6217621b17661a5b794b1937632b3819731a621762163219540914021303210b17661a5b17575a390a3a2738273527381732173a0737632703287a1b57153715031a62176216321a02121303210b17661a5b175b794a97475a3b783a27381732173a073))).map Grid.toRows)
private def box27686_28_gram2211_run32 : Option (Grid 12) := box27686_28_gram2211_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2211_run32_eq : (box27686_28_gram2211_run0.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b283b371b176b193b783b781b381b17661a5b193b781b381a6217621b17661a5b193b381a6217621b17661a5b794b1937632b3819731a621762163219540914021303210b17661a5b17575a390a3a2738273527381732173a0737632703287a1b57153715031a62176216321a02121303210b17661a5b175b794a97475a3b783a27381732173a073)) = box27686_28_gram2211_run32 := by decide +kernel

private def box27686_28_gram2211_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2211_run32.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b283b371b176b193b783b781b381b17661a5b193b781b381a6217621b17661a5b193b381a6217621b17661a5b794b1937632b3819731a621762163219540914021303210b17661a5))).map Grid.toRows)
private def box27686_28_gram2211_run64 : Option (Grid 12) := box27686_28_gram2211_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2211_run64_eq : (box27686_28_gram2211_run32.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b283b371b176b193b783b781b381b17661a5b193b781b381a6217621b17661a5b193b381a6217621b17661a5b794b1937632b3819731a621762163219540914021303210b17661a5)) = box27686_28_gram2211_run64 := by decide +kernel

private def box27686_28_gram2211_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2211_run64.bind (run row27686Orientation.signs 8 0x21b6b265b593b193b283b371b176b193))).map Grid.toRows)
private def box27686_28_gram2211_run96 : Option (Grid 12) := box27686_28_gram2211_run96Rows.map Grid.ofRows
private theorem box27686_28_gram2211_run96_eq : (box27686_28_gram2211_run64.bind (run row27686Orientation.signs 8 0x21b6b265b593b193b283b371b176b193)) = box27686_28_gram2211_run96 := by decide +kernel

private theorem box27686_28_gram2211_run : box27686_28_gram2209_right.bind (run row27686Orientation.signs 104 0x21b6b265b593b193b283b371b176b193b783b781b381b17661a5b193b781b381a6217621b17661a5b193b381a6217621b17661a5b794b1937632b3819731a621762163219540914021303210b17661a5b17575a390a3a2738273527381732173a0737632703287a1b57153715031a62176216321a02121303210b17661a5b175b794a97475a3b783a27381732173a07397539543b16287a153719731a621762191402130321061a575a3a27381732173914387a153714031a6212130321043a761a587a375a3a2732173a3714371a621) = box27686_28_gram2211_run96 :=
  run_from_eq row27686Orientation.signs 32 72 0x21b6b265b593b193b283b371b176b193b783b781b381b17661a5b193b781b381a6217621b17661a5b193b381a6217621b17661a5b794b1937632b3819731a621762163219540914021303210b17661a5b17575a390a3a2738273527381732173a0737632703287a1b57153715031a62176216321a02121303210b17661a5b175b794a97475a3b783a27381732173a07397539543b16287a153719731a621762191402130321061a575a3a27381732173914387a153714031a6212130321043a761a587a375a3a2732173a3714371a621 box27686_28_gram2211_run0_eq (run_from_eq row27686Orientation.signs 32 40 0x21b6b265b593b193b283b371b176b193b783b781b381b17661a5b193b781b381a6217621b17661a5b193b381a6217621b17661a5b794b1937632b3819731a621762163219540914021303210b17661a5b17575a390a3a2738273527381732173a0737632703287a1b57153715031a62176216321a02121303210b17661a5b175b794a97475a3b783a27381732173a073 box27686_28_gram2211_run32_eq (run_from_eq row27686Orientation.signs 32 8 0x21b6b265b593b193b283b371b176b193b783b781b381b17661a5b193b781b381a6217621b17661a5b193b381a6217621b17661a5b794b1937632b3819731a621762163219540914021303210b17661a5 box27686_28_gram2211_run64_eq (box27686_28_gram2211_run96_eq)))

def box27686_28_gram2211 : Tree 12 := .close 104 0x21b6b265b593b193b283b371b176b193b783b781b381b17661a5b193b781b381a6217621b17661a5b193b381a6217621b17661a5b794b1937632b3819731a621762163219540914021303210b17661a5b17575a390a3a2738273527381732173a0737632703287a1b57153715031a62176216321a02121303210b17661a5b175b794a97475a3b783a27381732173a07397539543b16287a153719731a621762191402130321061a575a3a27381732173914387a153714031a6212130321043a761a587a375a3a2732173a3714371a621
private theorem box27686_28_gram2211_checked : box27686_28_gram2211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2209_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2211_run (by decide +kernel)

def box27686_28_gram2209 : Tree 12 := .split 25 0x2130321061a5a273a62191402130321061a59574a27321734031a6212130321043a787a3a2732173a4715471a37143719731 3 7 (26836568162469) box27686_28_gram2210 box27686_28_gram2211
private theorem box27686_28_gram2209_checked : box27686_28_gram2209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2201_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2209_run box27686_28_gram2209_left_eq box27686_28_gram2209_right_eq box27686_28_gram2210_checked box27686_28_gram2211_checked

def box27686_28_gram2201 : Tree 12 := .split 4 0x9140403143a754a1 1 7 (-39887057426491) box27686_28_gram2202 box27686_28_gram2209
theorem box27686_28_gram2201_checked : box27686_28_gram2201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2200_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2201_run box27686_28_gram2201_left_eq box27686_28_gram2201_right_eq box27686_28_gram2202_checked box27686_28_gram2209_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
