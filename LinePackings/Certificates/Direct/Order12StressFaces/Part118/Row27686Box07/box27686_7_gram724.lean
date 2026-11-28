module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_7_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram723_left.bind (run row27686Orientation.signs 2 0x437575a3))).map Grid.toRows)
private def box27686_7_gram724_run0 : Option (Grid 12) := box27686_7_gram724_run0Rows.map Grid.ofRows
private theorem box27686_7_gram724_run0_eq : (box27686_7_gram723_left.bind (run row27686Orientation.signs 2 0x437575a3)) = box27686_7_gram724_run0 := by decide +kernel

private theorem box27686_7_gram724_run : box27686_7_gram723_left.bind (run row27686Orientation.signs 2 0x437575a3) = box27686_7_gram724_run0 :=
  box27686_7_gram724_run0_eq

private def box27686_7_gram724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram724_run0 0 0 1 10 (181778218432959) false).map Grid.toRows)
private def box27686_7_gram724_left : Option (Grid 12) := box27686_7_gram724_leftRows.map Grid.ofRows
private theorem box27686_7_gram724_left_eq : splitChild? row27686Orientation.signs box27686_7_gram724_run0 0 0 1 10 (181778218432959) false = box27686_7_gram724_left := by decide +kernel

private def box27686_7_gram724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram724_run0 0 0 1 10 (181778218432959) true).map Grid.toRows)
private def box27686_7_gram724_right : Option (Grid 12) := box27686_7_gram724_rightRows.map Grid.ofRows
private theorem box27686_7_gram724_right_eq : splitChild? row27686Orientation.signs box27686_7_gram724_run0 0 0 1 10 (181778218432959) true = box27686_7_gram724_right := by decide +kernel

private def box27686_7_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram724_left.bind (run row27686Orientation.signs 1 0xa931))).map Grid.toRows)
private def box27686_7_gram725_run0 : Option (Grid 12) := box27686_7_gram725_run0Rows.map Grid.ofRows
private theorem box27686_7_gram725_run0_eq : (box27686_7_gram724_left.bind (run row27686Orientation.signs 1 0xa931)) = box27686_7_gram725_run0 := by decide +kernel

private theorem box27686_7_gram725_run : box27686_7_gram724_left.bind (run row27686Orientation.signs 1 0xa931) = box27686_7_gram725_run0 :=
  box27686_7_gram725_run0_eq

private def box27686_7_gram725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram725_run0 0 0 1 7 (-87828585099818) false).map Grid.toRows)
private def box27686_7_gram725_left : Option (Grid 12) := box27686_7_gram725_leftRows.map Grid.ofRows
private theorem box27686_7_gram725_left_eq : splitChild? row27686Orientation.signs box27686_7_gram725_run0 0 0 1 7 (-87828585099818) false = box27686_7_gram725_left := by decide +kernel

private def box27686_7_gram725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram725_run0 0 0 1 7 (-87828585099818) true).map Grid.toRows)
private def box27686_7_gram725_right : Option (Grid 12) := box27686_7_gram725_rightRows.map Grid.ofRows
private theorem box27686_7_gram725_right_eq : splitChild? row27686Orientation.signs box27686_7_gram725_run0 0 0 1 7 (-87828585099818) true = box27686_7_gram725_right := by decide +kernel

private def box27686_7_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram725_left.bind (run row27686Orientation.signs 10 0x98a3a9409230a0519541a3415073a47143717031))).map Grid.toRows)
private def box27686_7_gram726_run0 : Option (Grid 12) := box27686_7_gram726_run0Rows.map Grid.ofRows
private theorem box27686_7_gram726_run0_eq : (box27686_7_gram725_left.bind (run row27686Orientation.signs 10 0x98a3a9409230a0519541a3415073a47143717031)) = box27686_7_gram726_run0 := by decide +kernel

private theorem box27686_7_gram726_run : box27686_7_gram725_left.bind (run row27686Orientation.signs 10 0x98a3a9409230a0519541a3415073a47143717031) = box27686_7_gram726_run0 :=
  box27686_7_gram726_run0_eq

private def box27686_7_gram726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram726_run0 0 0 3 7 (24322323144044) false).map Grid.toRows)
private def box27686_7_gram726_left : Option (Grid 12) := box27686_7_gram726_leftRows.map Grid.ofRows
private theorem box27686_7_gram726_left_eq : splitChild? row27686Orientation.signs box27686_7_gram726_run0 0 0 3 7 (24322323144044) false = box27686_7_gram726_left := by decide +kernel

private def box27686_7_gram726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram726_run0 0 0 3 7 (24322323144044) true).map Grid.toRows)
private def box27686_7_gram726_right : Option (Grid 12) := box27686_7_gram726_rightRows.map Grid.ofRows
private theorem box27686_7_gram726_right_eq : splitChild? row27686Orientation.signs box27686_7_gram726_run0 0 0 3 7 (24322323144044) true = box27686_7_gram726_right := by decide +kernel

private def box27686_7_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram726_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_7_gram727_run0 : Option (Grid 12) := box27686_7_gram727_run0Rows.map Grid.ofRows
private theorem box27686_7_gram727_run0_eq : (box27686_7_gram726_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_7_gram727_run0 := by decide +kernel

private theorem box27686_7_gram727_run : box27686_7_gram726_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_7_gram727_run0 :=
  box27686_7_gram727_run0_eq

private def box27686_7_gram727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram727_run0 0 0 1 10 (170034514266316) false).map Grid.toRows)
private def box27686_7_gram727_left : Option (Grid 12) := box27686_7_gram727_leftRows.map Grid.ofRows
private theorem box27686_7_gram727_left_eq : splitChild? row27686Orientation.signs box27686_7_gram727_run0 0 0 1 10 (170034514266316) false = box27686_7_gram727_left := by decide +kernel

private def box27686_7_gram727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram727_run0 0 0 1 10 (170034514266316) true).map Grid.toRows)
private def box27686_7_gram727_right : Option (Grid 12) := box27686_7_gram727_rightRows.map Grid.ofRows
private theorem box27686_7_gram727_right_eq : splitChild? row27686Orientation.signs box27686_7_gram727_run0 0 0 1 10 (170034514266316) true = box27686_7_gram727_right := by decide +kernel

private def box27686_7_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram727_left.bind (run row27686Orientation.signs 15 0xa27332a0a273a05132a0a2735073a34132a084a797a387a3a273a471a051))).map Grid.toRows)
private def box27686_7_gram728_run0 : Option (Grid 12) := box27686_7_gram728_run0Rows.map Grid.ofRows
private theorem box27686_7_gram728_run0_eq : (box27686_7_gram727_left.bind (run row27686Orientation.signs 15 0xa27332a0a273a05132a0a2735073a34132a084a797a387a3a273a471a051)) = box27686_7_gram728_run0 := by decide +kernel

private theorem box27686_7_gram728_run : box27686_7_gram727_left.bind (run row27686Orientation.signs 15 0xa27332a0a273a05132a0a2735073a34132a084a797a387a3a273a471a051) = box27686_7_gram728_run0 :=
  box27686_7_gram728_run0_eq

private def box27686_7_gram728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram728_run0 0 0 1 7 (-99572289266461) false).map Grid.toRows)
private def box27686_7_gram728_left : Option (Grid 12) := box27686_7_gram728_leftRows.map Grid.ofRows
private theorem box27686_7_gram728_left_eq : splitChild? row27686Orientation.signs box27686_7_gram728_run0 0 0 1 7 (-99572289266461) false = box27686_7_gram728_left := by decide +kernel

private def box27686_7_gram728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram728_run0 0 0 1 7 (-99572289266461) true).map Grid.toRows)
private def box27686_7_gram728_right : Option (Grid 12) := box27686_7_gram728_rightRows.map Grid.ofRows
private theorem box27686_7_gram728_right_eq : splitChild? row27686Orientation.signs box27686_7_gram728_run0 0 0 1 7 (-99572289266461) true = box27686_7_gram728_right := by decide +kernel

private def box27686_7_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram728_left.bind (run row27686Orientation.signs 32 0x52b6529696a5b2a3b5739573527396715371a62192a0a9409140b39861a5b794b78397839873a2739173217376a2a0515031a62132a0974061a5a67587a375a390a3a983a2735371a341a0414031a621a940984061a5a67584932173a073807375a1a47184714371703132a0))).map Grid.toRows)
private def box27686_7_gram729_run0 : Option (Grid 12) := box27686_7_gram729_run0Rows.map Grid.ofRows
private theorem box27686_7_gram729_run0_eq : (box27686_7_gram728_left.bind (run row27686Orientation.signs 32 0x52b6529696a5b2a3b5739573527396715371a62192a0a9409140b39861a5b794b78397839873a2739173217376a2a0515031a62132a0974061a5a67587a375a390a3a983a2735371a341a0414031a621a940984061a5a67584932173a073807375a1a47184714371703132a0)) = box27686_7_gram729_run0 := by decide +kernel

private def box27686_7_gram729_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram729_run0.bind (run row27686Orientation.signs 22 0x52b6529696a5b2a3b5739573527396715371a62192a0a9409140b39861a5b794b78397839873a27391732173))).map Grid.toRows)
private def box27686_7_gram729_run32 : Option (Grid 12) := box27686_7_gram729_run32Rows.map Grid.ofRows
private theorem box27686_7_gram729_run32_eq : (box27686_7_gram729_run0.bind (run row27686Orientation.signs 22 0x52b6529696a5b2a3b5739573527396715371a62192a0a9409140b39861a5b794b78397839873a27391732173)) = box27686_7_gram729_run32 := by decide +kernel

private theorem box27686_7_gram729_run : box27686_7_gram728_left.bind (run row27686Orientation.signs 54 0x52b6529696a5b2a3b5739573527396715371a62192a0a9409140b39861a5b794b78397839873a2739173217376a2a0515031a62132a0974061a5a67587a375a390a3a983a2735371a341a0414031a621a940984061a5a67584932173a073807375a1a47184714371703132a0) = box27686_7_gram729_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x52b6529696a5b2a3b5739573527396715371a62192a0a9409140b39861a5b794b78397839873a2739173217376a2a0515031a62132a0974061a5a67587a375a390a3a983a2735371a341a0414031a621a940984061a5a67584932173a073807375a1a47184714371703132a0 box27686_7_gram729_run0_eq (box27686_7_gram729_run32_eq)

def box27686_7_gram729 : Tree 12 := .close 54 0x52b6529696a5b2a3b5739573527396715371a62192a0a9409140b39861a5b794b78397839873a2739173217376a2a0515031a62132a0974061a5a67587a375a390a3a983a2735371a341a0414031a621a940984061a5a67584932173a073807375a1a47184714371703132a0
private theorem box27686_7_gram729_checked : box27686_7_gram729.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram728_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram729_run (by decide +kernel)

private def box27686_7_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram728_right.bind (run row27686Orientation.signs 32 0x96b898b69671862176219740914096b861a590a382739173217376a2a621862132a061a587939873a27382732173a6536352a051503132a0a9409840974087a3a27352738073637284715371a341a04140313270a67587a375a1a47143717031))).map Grid.toRows)
private def box27686_7_gram730_run0 : Option (Grid 12) := box27686_7_gram730_run0Rows.map Grid.ofRows
private theorem box27686_7_gram730_run0_eq : (box27686_7_gram728_right.bind (run row27686Orientation.signs 32 0x96b898b69671862176219740914096b861a590a382739173217376a2a621862132a061a587939873a27382732173a6536352a051503132a0a9409840974087a3a27352738073637284715371a341a04140313270a67587a375a1a47143717031)) = box27686_7_gram730_run0 := by decide +kernel

private def box27686_7_gram730_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram730_run0.bind (run row27686Orientation.signs 16 0x96b898b69671862176219740914096b861a590a382739173217376a2a6218621))).map Grid.toRows)
private def box27686_7_gram730_run32 : Option (Grid 12) := box27686_7_gram730_run32Rows.map Grid.ofRows
private theorem box27686_7_gram730_run32_eq : (box27686_7_gram730_run0.bind (run row27686Orientation.signs 16 0x96b898b69671862176219740914096b861a590a382739173217376a2a6218621)) = box27686_7_gram730_run32 := by decide +kernel

private theorem box27686_7_gram730_run : box27686_7_gram728_right.bind (run row27686Orientation.signs 48 0x96b898b69671862176219740914096b861a590a382739173217376a2a621862132a061a587939873a27382732173a6536352a051503132a0a9409840974087a3a27352738073637284715371a341a04140313270a67587a375a1a47143717031) = box27686_7_gram730_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x96b898b69671862176219740914096b861a590a382739173217376a2a621862132a061a587939873a27382732173a6536352a051503132a0a9409840974087a3a27352738073637284715371a341a04140313270a67587a375a1a47143717031 box27686_7_gram730_run0_eq (box27686_7_gram730_run32_eq)

def box27686_7_gram730 : Tree 12 := .close 48 0x96b898b69671862176219740914096b861a590a382739173217376a2a621862132a061a587939873a27382732173a6536352a051503132a0a9409840974087a3a27352738073637284715371a341a04140313270a67587a375a1a47143717031
private theorem box27686_7_gram730_checked : box27686_7_gram730.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram728_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram730_run (by decide +kernel)

def box27686_7_gram728 : Tree 12 := .split 15 0xa27332a0a273a05132a0a2735073a34132a084a797a387a3a273a471a051 1 7 (-99572289266461) box27686_7_gram729 box27686_7_gram730
private theorem box27686_7_gram728_checked : box27686_7_gram728.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram727_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram728_run box27686_7_gram728_left_eq box27686_7_gram728_right_eq box27686_7_gram729_checked box27686_7_gram730_checked

private def box27686_7_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram727_right.bind (run row27686Orientation.signs 32 0x9761769097607620961060a996b898b661a5a651a621862196a086b996b861a56052a621862196a061a5a67590a3a9839873a273827352732173a65391436352605287a132a0a940974087a375a381a390a3a273527363725371a341a031403132a0a940984043a797a375a390a380a38493a983a2735371a341a031403132a0a94084a743a787a375a3a27380a1a471a051a341a031))).map Grid.toRows)
private def box27686_7_gram731_run0 : Option (Grid 12) := box27686_7_gram731_run0Rows.map Grid.ofRows
private theorem box27686_7_gram731_run0_eq : (box27686_7_gram727_right.bind (run row27686Orientation.signs 32 0x9761769097607620961060a996b898b661a5a651a621862196a086b996b861a56052a621862196a061a5a67590a3a9839873a273827352732173a65391436352605287a132a0a940974087a375a381a390a3a273527363725371a341a031403132a0a940984043a797a375a390a380a38493a983a2735371a341a031403132a0a94084a743a787a375a3a27380a1a471a051a341a031)) = box27686_7_gram731_run0 := by decide +kernel

private def box27686_7_gram731_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram731_run0.bind (run row27686Orientation.signs 32 0x9761769097607620961060a996b898b661a5a651a621862196a086b996b861a56052a621862196a061a5a67590a3a9839873a273827352732173a65391436352605287a132a0a940974087a375a381a390a3a2735273))).map Grid.toRows)
private def box27686_7_gram731_run32 : Option (Grid 12) := box27686_7_gram731_run32Rows.map Grid.ofRows
private theorem box27686_7_gram731_run32_eq : (box27686_7_gram731_run0.bind (run row27686Orientation.signs 32 0x9761769097607620961060a996b898b661a5a651a621862196a086b996b861a56052a621862196a061a5a67590a3a9839873a273827352732173a65391436352605287a132a0a940974087a375a381a390a3a2735273)) = box27686_7_gram731_run32 := by decide +kernel

private def box27686_7_gram731_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram731_run32.bind (run row27686Orientation.signs 11 0x9761769097607620961060a996b898b661a5a651a621))).map Grid.toRows)
private def box27686_7_gram731_run64 : Option (Grid 12) := box27686_7_gram731_run64Rows.map Grid.ofRows
private theorem box27686_7_gram731_run64_eq : (box27686_7_gram731_run32.bind (run row27686Orientation.signs 11 0x9761769097607620961060a996b898b661a5a651a621)) = box27686_7_gram731_run64 := by decide +kernel

private theorem box27686_7_gram731_run : box27686_7_gram727_right.bind (run row27686Orientation.signs 75 0x9761769097607620961060a996b898b661a5a651a621862196a086b996b861a56052a621862196a061a5a67590a3a9839873a273827352732173a65391436352605287a132a0a940974087a375a381a390a3a273527363725371a341a031403132a0a940984043a797a375a390a380a38493a983a2735371a341a031403132a0a94084a743a787a375a3a27380a1a471a051a341a031) = box27686_7_gram731_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x9761769097607620961060a996b898b661a5a651a621862196a086b996b861a56052a621862196a061a5a67590a3a9839873a273827352732173a65391436352605287a132a0a940974087a375a381a390a3a273527363725371a341a031403132a0a940984043a797a375a390a380a38493a983a2735371a341a031403132a0a94084a743a787a375a3a27380a1a471a051a341a031 box27686_7_gram731_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x9761769097607620961060a996b898b661a5a651a621862196a086b996b861a56052a621862196a061a5a67590a3a9839873a273827352732173a65391436352605287a132a0a940974087a375a381a390a3a2735273 box27686_7_gram731_run32_eq (box27686_7_gram731_run64_eq))

def box27686_7_gram731 : Tree 12 := .close 75 0x9761769097607620961060a996b898b661a5a651a621862196a086b996b861a56052a621862196a061a5a67590a3a9839873a273827352732173a65391436352605287a132a0a940974087a375a381a390a3a273527363725371a341a031403132a0a940984043a797a375a390a380a38493a983a2735371a341a031403132a0a94084a743a787a375a3a27380a1a471a051a341a031
private theorem box27686_7_gram731_checked : box27686_7_gram731.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram727_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram731_run (by decide +kernel)

def box27686_7_gram727 : Tree 12 := .split 2 0x32707031 1 10 (170034514266316) box27686_7_gram728 box27686_7_gram731
private theorem box27686_7_gram727_checked : box27686_7_gram727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram726_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram727_run box27686_7_gram727_left_eq box27686_7_gram727_right_eq box27686_7_gram728_checked box27686_7_gram731_checked

private def box27686_7_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram726_right.bind (run row27686Orientation.signs 22 0xa273a3415031403132a0a2738073537132a084a743a797a387a375a38493a273a34132706371537143717031))).map Grid.toRows)
private def box27686_7_gram732_run0 : Option (Grid 12) := box27686_7_gram732_run0Rows.map Grid.ofRows
private theorem box27686_7_gram732_run0_eq : (box27686_7_gram726_right.bind (run row27686Orientation.signs 22 0xa273a3415031403132a0a2738073537132a084a743a797a387a375a38493a273a34132706371537143717031)) = box27686_7_gram732_run0 := by decide +kernel

private theorem box27686_7_gram732_run : box27686_7_gram726_right.bind (run row27686Orientation.signs 22 0xa273a3415031403132a0a2738073537132a084a743a797a387a375a38493a273a34132706371537143717031) = box27686_7_gram732_run0 :=
  box27686_7_gram732_run0_eq

private def box27686_7_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram732_run0 0 0 1 10 (170034514266316) false).map Grid.toRows)
private def box27686_7_gram732_left : Option (Grid 12) := box27686_7_gram732_leftRows.map Grid.ofRows
private theorem box27686_7_gram732_left_eq : splitChild? row27686Orientation.signs box27686_7_gram732_run0 0 0 1 10 (170034514266316) false = box27686_7_gram732_left := by decide +kernel

private def box27686_7_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram732_run0 0 0 1 10 (170034514266316) true).map Grid.toRows)
private def box27686_7_gram732_right : Option (Grid 12) := box27686_7_gram732_rightRows.map Grid.ofRows
private theorem box27686_7_gram732_right_eq : splitChild? row27686Orientation.signs box27686_7_gram732_run0 0 0 1 10 (170034514266316) true = box27686_7_gram732_right := by decide +kernel

private def box27686_7_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram732_left.bind (run row27686Orientation.signs 32 0x98b696a586a5a965a693a983987395738573956296715371a6517621632192a032a0a9409740914096b861a592a390a387939873a273527391732173a651a051a3415031a621862132a0a940974061a590a3a983a2738273217376a24031a62132a0a94043a761a5a67587a375a390a3a2732173a65363525371a051a3415031403132a043a775a3a273527363725371a34132a0a940984084a743a787a375a38493a983a27382a1a471a051a34132a09840))).map Grid.toRows)
private def box27686_7_gram733_run0 : Option (Grid 12) := box27686_7_gram733_run0Rows.map Grid.ofRows
private theorem box27686_7_gram733_run0_eq : (box27686_7_gram732_left.bind (run row27686Orientation.signs 32 0x98b696a586a5a965a693a983987395738573956296715371a6517621632192a032a0a9409740914096b861a592a390a387939873a273527391732173a651a051a3415031a621862132a0a940974061a590a3a983a2738273217376a24031a62132a0a94043a761a5a67587a375a390a3a2732173a65363525371a051a3415031403132a043a775a3a273527363725371a34132a0a940984084a743a787a375a38493a983a27382a1a471a051a34132a09840)) = box27686_7_gram733_run0 := by decide +kernel

private def box27686_7_gram733_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram733_run0.bind (run row27686Orientation.signs 32 0x98b696a586a5a965a693a983987395738573956296715371a6517621632192a032a0a9409740914096b861a592a390a387939873a273527391732173a651a051a3415031a621862132a0a940974061a590a3a983a2738273217376a24031a62132a0a94043a761a5a67587a375a390a3a273))).map Grid.toRows)
private def box27686_7_gram733_run32 : Option (Grid 12) := box27686_7_gram733_run32Rows.map Grid.ofRows
private theorem box27686_7_gram733_run32_eq : (box27686_7_gram733_run0.bind (run row27686Orientation.signs 32 0x98b696a586a5a965a693a983987395738573956296715371a6517621632192a032a0a9409740914096b861a592a390a387939873a273527391732173a651a051a3415031a621862132a0a940974061a590a3a983a2738273217376a24031a62132a0a94043a761a5a67587a375a390a3a273)) = box27686_7_gram733_run32 := by decide +kernel

private def box27686_7_gram733_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram733_run32.bind (run row27686Orientation.signs 25 0x98b696a586a5a965a693a983987395738573956296715371a6517621632192a032a0a9409740914096b861a592a390a38793))).map Grid.toRows)
private def box27686_7_gram733_run64 : Option (Grid 12) := box27686_7_gram733_run64Rows.map Grid.ofRows
private theorem box27686_7_gram733_run64_eq : (box27686_7_gram733_run32.bind (run row27686Orientation.signs 25 0x98b696a586a5a965a693a983987395738573956296715371a6517621632192a032a0a9409740914096b861a592a390a38793)) = box27686_7_gram733_run64 := by decide +kernel

private theorem box27686_7_gram733_run : box27686_7_gram732_left.bind (run row27686Orientation.signs 89 0x98b696a586a5a965a693a983987395738573956296715371a6517621632192a032a0a9409740914096b861a592a390a387939873a273527391732173a651a051a3415031a621862132a0a940974061a590a3a983a2738273217376a24031a62132a0a94043a761a5a67587a375a390a3a2732173a65363525371a051a3415031403132a043a775a3a273527363725371a34132a0a940984084a743a787a375a38493a983a27382a1a471a051a34132a09840) = box27686_7_gram733_run64 :=
  run_from_eq row27686Orientation.signs 32 57 0x98b696a586a5a965a693a983987395738573956296715371a6517621632192a032a0a9409740914096b861a592a390a387939873a273527391732173a651a051a3415031a621862132a0a940974061a590a3a983a2738273217376a24031a62132a0a94043a761a5a67587a375a390a3a2732173a65363525371a051a3415031403132a043a775a3a273527363725371a34132a0a940984084a743a787a375a38493a983a27382a1a471a051a34132a09840 box27686_7_gram733_run0_eq (run_from_eq row27686Orientation.signs 32 25 0x98b696a586a5a965a693a983987395738573956296715371a6517621632192a032a0a9409740914096b861a592a390a387939873a273527391732173a651a051a3415031a621862132a0a940974061a590a3a983a2738273217376a24031a62132a0a94043a761a5a67587a375a390a3a273 box27686_7_gram733_run32_eq (box27686_7_gram733_run64_eq))

def box27686_7_gram733 : Tree 12 := .close 89 0x98b696a586a5a965a693a983987395738573956296715371a6517621632192a032a0a9409740914096b861a592a390a387939873a273527391732173a651a051a3415031a621862132a0a940974061a590a3a983a2738273217376a24031a62132a0a94043a761a5a67587a375a390a3a2732173a65363525371a051a3415031403132a043a775a3a273527363725371a34132a0a940984084a743a787a375a38493a983a27382a1a471a051a34132a09840
private theorem box27686_7_gram733_checked : box27686_7_gram733.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram732_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram733_run (by decide +kernel)

private def box27686_7_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram732_right.bind (run row27686Orientation.signs 32 0x769396839753769296729762956276918621632132a0974086b963b996b8b3a8b39861a59873a2734031a621862196a032a09740914043a761a5a67587a375a392a381a390a370a3a27382732173a653914376a2635260525371a341a031403132a0a94043a787a375a390a3a983a273527363725371a341a031403132a0a940984084a743a787a375a382a1a471a051a341))).map Grid.toRows)
private def box27686_7_gram734_run0 : Option (Grid 12) := box27686_7_gram734_run0Rows.map Grid.ofRows
private theorem box27686_7_gram734_run0_eq : (box27686_7_gram732_right.bind (run row27686Orientation.signs 32 0x769396839753769296729762956276918621632132a0974086b963b996b8b3a8b39861a59873a2734031a621862196a032a09740914043a761a5a67587a375a392a381a390a370a3a27382732173a653914376a2635260525371a341a031403132a0a94043a787a375a390a3a983a273527363725371a341a031403132a0a940984084a743a787a375a382a1a471a051a341)) = box27686_7_gram734_run0 := by decide +kernel

private def box27686_7_gram734_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram734_run0.bind (run row27686Orientation.signs 32 0x769396839753769296729762956276918621632132a0974086b963b996b8b3a8b39861a59873a2734031a621862196a032a09740914043a761a5a67587a375a392a381a390a370a3a27382732173a6539143))).map Grid.toRows)
private def box27686_7_gram734_run32 : Option (Grid 12) := box27686_7_gram734_run32Rows.map Grid.ofRows
private theorem box27686_7_gram734_run32_eq : (box27686_7_gram734_run0.bind (run row27686Orientation.signs 32 0x769396839753769296729762956276918621632132a0974086b963b996b8b3a8b39861a59873a2734031a621862196a032a09740914043a761a5a67587a375a392a381a390a370a3a27382732173a6539143)) = box27686_7_gram734_run32 := by decide +kernel

private def box27686_7_gram734_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram734_run32.bind (run row27686Orientation.signs 9 0x769396839753769296729762956276918621))).map Grid.toRows)
private def box27686_7_gram734_run64 : Option (Grid 12) := box27686_7_gram734_run64Rows.map Grid.ofRows
private theorem box27686_7_gram734_run64_eq : (box27686_7_gram734_run32.bind (run row27686Orientation.signs 9 0x769396839753769296729762956276918621)) = box27686_7_gram734_run64 := by decide +kernel

private theorem box27686_7_gram734_run : box27686_7_gram732_right.bind (run row27686Orientation.signs 73 0x769396839753769296729762956276918621632132a0974086b963b996b8b3a8b39861a59873a2734031a621862196a032a09740914043a761a5a67587a375a392a381a390a370a3a27382732173a653914376a2635260525371a341a031403132a0a94043a787a375a390a3a983a273527363725371a341a031403132a0a940984084a743a787a375a382a1a471a051a341) = box27686_7_gram734_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x769396839753769296729762956276918621632132a0974086b963b996b8b3a8b39861a59873a2734031a621862196a032a09740914043a761a5a67587a375a392a381a390a370a3a27382732173a653914376a2635260525371a341a031403132a0a94043a787a375a390a3a983a273527363725371a341a031403132a0a940984084a743a787a375a382a1a471a051a341 box27686_7_gram734_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x769396839753769296729762956276918621632132a0974086b963b996b8b3a8b39861a59873a2734031a621862196a032a09740914043a761a5a67587a375a392a381a390a370a3a27382732173a6539143 box27686_7_gram734_run32_eq (box27686_7_gram734_run64_eq))

def box27686_7_gram734 : Tree 12 := .close 73 0x769396839753769296729762956276918621632132a0974086b963b996b8b3a8b39861a59873a2734031a621862196a032a09740914043a761a5a67587a375a392a381a390a370a3a27382732173a653914376a2635260525371a341a031403132a0a94043a787a375a390a3a983a273527363725371a341a031403132a0a940984084a743a787a375a382a1a471a051a341
private theorem box27686_7_gram734_checked : box27686_7_gram734.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram732_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram734_run (by decide +kernel)

def box27686_7_gram732 : Tree 12 := .split 22 0xa273a3415031403132a0a2738073537132a084a743a797a387a375a38493a273a34132706371537143717031 1 10 (170034514266316) box27686_7_gram733 box27686_7_gram734
private theorem box27686_7_gram732_checked : box27686_7_gram732.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram726_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram732_run box27686_7_gram732_left_eq box27686_7_gram732_right_eq box27686_7_gram733_checked box27686_7_gram734_checked

def box27686_7_gram726 : Tree 12 := .split 10 0x98a3a9409230a0519541a3415073a47143717031 3 7 (24322323144044) box27686_7_gram727 box27686_7_gram732
private theorem box27686_7_gram726_checked : box27686_7_gram726.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram725_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram726_run box27686_7_gram726_left_eq box27686_7_gram726_right_eq box27686_7_gram727_checked box27686_7_gram732_checked

private def box27686_7_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram725_right.bind (run row27686Orientation.signs 8 0x92309541a341327087a1a47143717031))).map Grid.toRows)
private def box27686_7_gram735_run0 : Option (Grid 12) := box27686_7_gram735_run0Rows.map Grid.ofRows
private theorem box27686_7_gram735_run0_eq : (box27686_7_gram725_right.bind (run row27686Orientation.signs 8 0x92309541a341327087a1a47143717031)) = box27686_7_gram735_run0 := by decide +kernel

private theorem box27686_7_gram735_run : box27686_7_gram725_right.bind (run row27686Orientation.signs 8 0x92309541a341327087a1a47143717031) = box27686_7_gram735_run0 :=
  box27686_7_gram735_run0_eq

private def box27686_7_gram735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram735_run0 0 0 3 7 (24322323144044) false).map Grid.toRows)
private def box27686_7_gram735_left : Option (Grid 12) := box27686_7_gram735_leftRows.map Grid.ofRows
private theorem box27686_7_gram735_left_eq : splitChild? row27686Orientation.signs box27686_7_gram735_run0 0 0 3 7 (24322323144044) false = box27686_7_gram735_left := by decide +kernel

private def box27686_7_gram735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram735_run0 0 0 3 7 (24322323144044) true).map Grid.toRows)
private def box27686_7_gram735_right : Option (Grid 12) := box27686_7_gram735_rightRows.map Grid.ofRows
private theorem box27686_7_gram735_right_eq : splitChild? row27686Orientation.signs box27686_7_gram735_run0 0 0 3 7 (24322323144044) true = box27686_7_gram735_right := by decide +kernel

private def box27686_7_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram735_left.bind (run row27686Orientation.signs 22 0x82a132a0a2735273217332a0a27332a0a94084a787a375a35371a341a031403143a7637232a0a273a0737031))).map Grid.toRows)
private def box27686_7_gram736_run0 : Option (Grid 12) := box27686_7_gram736_run0Rows.map Grid.ofRows
private theorem box27686_7_gram736_run0_eq : (box27686_7_gram735_left.bind (run row27686Orientation.signs 22 0x82a132a0a2735273217332a0a27332a0a94084a787a375a35371a341a031403143a7637232a0a273a0737031)) = box27686_7_gram736_run0 := by decide +kernel

private theorem box27686_7_gram736_run : box27686_7_gram735_left.bind (run row27686Orientation.signs 22 0x82a132a0a2735273217332a0a27332a0a94084a787a375a35371a341a031403143a7637232a0a273a0737031) = box27686_7_gram736_run0 :=
  box27686_7_gram736_run0_eq

private def box27686_7_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram736_run0 0 0 1 7 (-76084880933175) false).map Grid.toRows)
private def box27686_7_gram736_left : Option (Grid 12) := box27686_7_gram736_leftRows.map Grid.ofRows
private theorem box27686_7_gram736_left_eq : splitChild? row27686Orientation.signs box27686_7_gram736_run0 0 0 1 7 (-76084880933175) false = box27686_7_gram736_left := by decide +kernel

private def box27686_7_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram736_run0 0 0 1 7 (-76084880933175) true).map Grid.toRows)
private def box27686_7_gram736_right : Option (Grid 12) := box27686_7_gram736_rightRows.map Grid.ofRows
private theorem box27686_7_gram736_right_eq : splitChild? row27686Orientation.signs box27686_7_gram736_run0 0 0 1 7 (-76084880933175) true = box27686_7_gram736_right := by decide +kernel

private def box27686_7_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram736_left.bind (run row27686Orientation.signs 32 0x926595749753956296715471762192a0a9409740914096b861a592a390a39873a27352732173a07391437692a05150314031a621862196a092a032a0a940974043a761a5a67597a387a375a390a3a2738273217360525371a051a34150314031a62132a0a940984043a761a5a67575a32173a07380735073a6536352a4718471537143717031))).map Grid.toRows)
private def box27686_7_gram737_run0 : Option (Grid 12) := box27686_7_gram737_run0Rows.map Grid.ofRows
private theorem box27686_7_gram737_run0_eq : (box27686_7_gram736_left.bind (run row27686Orientation.signs 32 0x926595749753956296715471762192a0a9409740914096b861a592a390a39873a27352732173a07391437692a05150314031a621862196a092a032a0a940974043a761a5a67597a387a375a390a3a2738273217360525371a051a34150314031a62132a0a940984043a761a5a67575a32173a07380735073a6536352a4718471537143717031)) = box27686_7_gram737_run0 := by decide +kernel

private def box27686_7_gram737_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram737_run0.bind (run row27686Orientation.signs 32 0x926595749753956296715471762192a0a9409740914096b861a592a390a39873a27352732173a07391437692a05150314031a621862196a092a032a0a940974043a761a5a675))).map Grid.toRows)
private def box27686_7_gram737_run32 : Option (Grid 12) := box27686_7_gram737_run32Rows.map Grid.ofRows
private theorem box27686_7_gram737_run32_eq : (box27686_7_gram737_run0.bind (run row27686Orientation.signs 32 0x926595749753956296715471762192a0a9409740914096b861a592a390a39873a27352732173a07391437692a05150314031a621862196a092a032a0a940974043a761a5a675)) = box27686_7_gram737_run32 := by decide +kernel

private def box27686_7_gram737_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram737_run32.bind (run row27686Orientation.signs 3 0x926595749753))).map Grid.toRows)
private def box27686_7_gram737_run64 : Option (Grid 12) := box27686_7_gram737_run64Rows.map Grid.ofRows
private theorem box27686_7_gram737_run64_eq : (box27686_7_gram737_run32.bind (run row27686Orientation.signs 3 0x926595749753)) = box27686_7_gram737_run64 := by decide +kernel

private theorem box27686_7_gram737_run : box27686_7_gram736_left.bind (run row27686Orientation.signs 67 0x926595749753956296715471762192a0a9409740914096b861a592a390a39873a27352732173a07391437692a05150314031a621862196a092a032a0a940974043a761a5a67597a387a375a390a3a2738273217360525371a051a34150314031a62132a0a940984043a761a5a67575a32173a07380735073a6536352a4718471537143717031) = box27686_7_gram737_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x926595749753956296715471762192a0a9409740914096b861a592a390a39873a27352732173a07391437692a05150314031a621862196a092a032a0a940974043a761a5a67597a387a375a390a3a2738273217360525371a051a34150314031a62132a0a940984043a761a5a67575a32173a07380735073a6536352a4718471537143717031 box27686_7_gram737_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x926595749753956296715471762192a0a9409740914096b861a592a390a39873a27352732173a07391437692a05150314031a621862196a092a032a0a940974043a761a5a675 box27686_7_gram737_run32_eq (box27686_7_gram737_run64_eq))

def box27686_7_gram737 : Tree 12 := .close 67 0x926595749753956296715471762192a0a9409740914096b861a592a390a39873a27352732173a07391437692a05150314031a621862196a092a032a0a940974043a761a5a67597a387a375a390a3a2738273217360525371a051a34150314031a62132a0a940984043a761a5a67575a32173a07380735073a6536352a4718471537143717031
private theorem box27686_7_gram737_checked : box27686_7_gram737.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram736_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram737_run (by decide +kernel)

private def box27686_7_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram736_right.bind (run row27686Orientation.signs 32 0x6295967597659265957497545273975395629652967154719731762192a032a0a9409740954061a575a392a390a3a273527321735073914376a2a47154715371a051a34150314031a62132a0a94043a761a5a67575a390a3a273a1732173a0735073a6536352a471a371537143717031))).map Grid.toRows)
private def box27686_7_gram738_run0 : Option (Grid 12) := box27686_7_gram738_run0Rows.map Grid.ofRows
private theorem box27686_7_gram738_run0_eq : (box27686_7_gram736_right.bind (run row27686Orientation.signs 32 0x6295967597659265957497545273975395629652967154719731762192a032a0a9409740954061a575a392a390a3a273527321735073914376a2a47154715371a051a34150314031a62132a0a94043a761a5a67575a390a3a273a1732173a0735073a6536352a471a371537143717031)) = box27686_7_gram738_run0 := by decide +kernel

private def box27686_7_gram738_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram738_run0.bind (run row27686Orientation.signs 24 0x6295967597659265957497545273975395629652967154719731762192a032a0a9409740954061a575a392a390a3a273))).map Grid.toRows)
private def box27686_7_gram738_run32 : Option (Grid 12) := box27686_7_gram738_run32Rows.map Grid.ofRows
private theorem box27686_7_gram738_run32_eq : (box27686_7_gram738_run0.bind (run row27686Orientation.signs 24 0x6295967597659265957497545273975395629652967154719731762192a032a0a9409740954061a575a392a390a3a273)) = box27686_7_gram738_run32 := by decide +kernel

private theorem box27686_7_gram738_run : box27686_7_gram736_right.bind (run row27686Orientation.signs 56 0x6295967597659265957497545273975395629652967154719731762192a032a0a9409740954061a575a392a390a3a273527321735073914376a2a47154715371a051a34150314031a62132a0a94043a761a5a67575a390a3a273a1732173a0735073a6536352a471a371537143717031) = box27686_7_gram738_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x6295967597659265957497545273975395629652967154719731762192a032a0a9409740954061a575a392a390a3a273527321735073914376a2a47154715371a051a34150314031a62132a0a94043a761a5a67575a390a3a273a1732173a0735073a6536352a471a371537143717031 box27686_7_gram738_run0_eq (box27686_7_gram738_run32_eq)

def box27686_7_gram738 : Tree 12 := .close 56 0x6295967597659265957497545273975395629652967154719731762192a032a0a9409740954061a575a392a390a3a273527321735073914376a2a47154715371a051a34150314031a62132a0a94043a761a5a67575a390a3a273a1732173a0735073a6536352a471a371537143717031
private theorem box27686_7_gram738_checked : box27686_7_gram738.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram736_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram738_run (by decide +kernel)

def box27686_7_gram736 : Tree 12 := .split 22 0x82a132a0a2735273217332a0a27332a0a94084a787a375a35371a341a031403143a7637232a0a273a0737031 1 7 (-76084880933175) box27686_7_gram737 box27686_7_gram738
private theorem box27686_7_gram736_checked : box27686_7_gram736.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram735_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram736_run box27686_7_gram736_left_eq box27686_7_gram736_right_eq box27686_7_gram737_checked box27686_7_gram738_checked

private def box27686_7_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram735_right.bind (run row27686Orientation.signs 23 0x637232a0a9409840914075a380a3a273a0515041403132a084a743a754715371a34143a787a375a3a273a0737031))).map Grid.toRows)
private def box27686_7_gram739_run0 : Option (Grid 12) := box27686_7_gram739_run0Rows.map Grid.ofRows
private theorem box27686_7_gram739_run0_eq : (box27686_7_gram735_right.bind (run row27686Orientation.signs 23 0x637232a0a9409840914075a380a3a273a0515041403132a084a743a754715371a34143a787a375a3a273a0737031)) = box27686_7_gram739_run0 := by decide +kernel

private theorem box27686_7_gram739_run : box27686_7_gram735_right.bind (run row27686Orientation.signs 23 0x637232a0a9409840914075a380a3a273a0515041403132a084a743a754715371a34143a787a375a3a273a0737031) = box27686_7_gram739_run0 :=
  box27686_7_gram739_run0_eq

private def box27686_7_gram739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram739_run0 0 0 1 7 (-76084880933175) false).map Grid.toRows)
private def box27686_7_gram739_left : Option (Grid 12) := box27686_7_gram739_leftRows.map Grid.ofRows
private theorem box27686_7_gram739_left_eq : splitChild? row27686Orientation.signs box27686_7_gram739_run0 0 0 1 7 (-76084880933175) false = box27686_7_gram739_left := by decide +kernel

private def box27686_7_gram739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram739_run0 0 0 1 7 (-76084880933175) true).map Grid.toRows)
private def box27686_7_gram739_right : Option (Grid 12) := box27686_7_gram739_rightRows.map Grid.ofRows
private theorem box27686_7_gram739_right_eq : splitChild? row27686Orientation.signs box27686_7_gram739_run0 0 0 1 7 (-76084880933175) true = box27686_7_gram739_right := by decide +kernel

private def box27686_7_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram739_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6637598739671862176219740914086b996b861a582a390a39873217396714031a621862132a0a9409740914061a5a27382732173914376a2a62132a043a761a5a67587a375a382a390a3a2732173a6536352a34140313270a940984084a743a784935273a0738073a072a4715371437197417031))).map Grid.toRows)
private def box27686_7_gram740_run0 : Option (Grid 12) := box27686_7_gram740_run0Rows.map Grid.ofRows
private theorem box27686_7_gram740_run0_eq : (box27686_7_gram739_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6637598739671862176219740914086b996b861a582a390a39873217396714031a621862132a0a9409740914061a5a27382732173914376a2a62132a043a761a5a67587a375a382a390a3a2732173a6536352a34140313270a940984084a743a784935273a0738073a072a4715371437197417031)) = box27686_7_gram740_run0 := by decide +kernel

private def box27686_7_gram740_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram740_run0.bind (run row27686Orientation.signs 29 0x63b8b39898b6637598739671862176219740914086b996b861a582a390a39873217396714031a621862132a0a9409740914061a5a27382732173))).map Grid.toRows)
private def box27686_7_gram740_run32 : Option (Grid 12) := box27686_7_gram740_run32Rows.map Grid.ofRows
private theorem box27686_7_gram740_run32_eq : (box27686_7_gram740_run0.bind (run row27686Orientation.signs 29 0x63b8b39898b6637598739671862176219740914086b996b861a582a390a39873217396714031a621862132a0a9409740914061a5a27382732173)) = box27686_7_gram740_run32 := by decide +kernel

private theorem box27686_7_gram740_run : box27686_7_gram739_left.bind (run row27686Orientation.signs 61 0x63b8b39898b6637598739671862176219740914086b996b861a582a390a39873217396714031a621862132a0a9409740914061a5a27382732173914376a2a62132a043a761a5a67587a375a382a390a3a2732173a6536352a34140313270a940984084a743a784935273a0738073a072a4715371437197417031) = box27686_7_gram740_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x63b8b39898b6637598739671862176219740914086b996b861a582a390a39873217396714031a621862132a0a9409740914061a5a27382732173914376a2a62132a043a761a5a67587a375a382a390a3a2732173a6536352a34140313270a940984084a743a784935273a0738073a072a4715371437197417031 box27686_7_gram740_run0_eq (box27686_7_gram740_run32_eq)

def box27686_7_gram740 : Tree 12 := .close 61 0x63b8b39898b6637598739671862176219740914086b996b861a582a390a39873217396714031a621862132a0a9409740914061a5a27382732173914376a2a62132a043a761a5a67587a375a382a390a3a2732173a6536352a34140313270a940984084a743a784935273a0738073a072a4715371437197417031
private theorem box27686_7_gram740_checked : box27686_7_gram740.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram739_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram740_run (by decide +kernel)

private def box27686_7_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram739_right.bind (run row27686Orientation.signs 32 0x7691976197317621914096b898b661a5967596a375a390a3a693987321739143769295626352957153719731862196a092a032a0a94098409740914043a761a5a67597a387a375a392a390a3a273827352732173a65391436352605282a184715371a051a3415031403132a0a94084a743a775a390a3a27352732173a07287a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_7_gram741_run0 : Option (Grid 12) := box27686_7_gram741_run0Rows.map Grid.ofRows
private theorem box27686_7_gram741_run0_eq : (box27686_7_gram739_right.bind (run row27686Orientation.signs 32 0x7691976197317621914096b898b661a5967596a375a390a3a693987321739143769295626352957153719731862196a092a032a0a94098409740914043a761a5a67597a387a375a392a390a3a273827352732173a65391436352605282a184715371a051a3415031403132a0a94084a743a775a390a3a27352732173a07287a1a471a3716371537143717031)) = box27686_7_gram741_run0 := by decide +kernel

private def box27686_7_gram741_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram741_run0.bind (run row27686Orientation.signs 32 0x7691976197317621914096b898b661a5967596a375a390a3a693987321739143769295626352957153719731862196a092a032a0a94098409740914043a761a5a67597a387a375a392a390a3))).map Grid.toRows)
private def box27686_7_gram741_run32 : Option (Grid 12) := box27686_7_gram741_run32Rows.map Grid.ofRows
private theorem box27686_7_gram741_run32_eq : (box27686_7_gram741_run0.bind (run row27686Orientation.signs 32 0x7691976197317621914096b898b661a5967596a375a390a3a693987321739143769295626352957153719731862196a092a032a0a94098409740914043a761a5a67597a387a375a392a390a3)) = box27686_7_gram741_run32 := by decide +kernel

private def box27686_7_gram741_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram741_run32.bind (run row27686Orientation.signs 6 0x7691976197317621914096b8))).map Grid.toRows)
private def box27686_7_gram741_run64 : Option (Grid 12) := box27686_7_gram741_run64Rows.map Grid.ofRows
private theorem box27686_7_gram741_run64_eq : (box27686_7_gram741_run32.bind (run row27686Orientation.signs 6 0x7691976197317621914096b8)) = box27686_7_gram741_run64 := by decide +kernel

private theorem box27686_7_gram741_run : box27686_7_gram739_right.bind (run row27686Orientation.signs 70 0x7691976197317621914096b898b661a5967596a375a390a3a693987321739143769295626352957153719731862196a092a032a0a94098409740914043a761a5a67597a387a375a392a390a3a273827352732173a65391436352605282a184715371a051a3415031403132a0a94084a743a775a390a3a27352732173a07287a1a471a3716371537143717031) = box27686_7_gram741_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x7691976197317621914096b898b661a5967596a375a390a3a693987321739143769295626352957153719731862196a092a032a0a94098409740914043a761a5a67597a387a375a392a390a3a273827352732173a65391436352605282a184715371a051a3415031403132a0a94084a743a775a390a3a27352732173a07287a1a471a3716371537143717031 box27686_7_gram741_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x7691976197317621914096b898b661a5967596a375a390a3a693987321739143769295626352957153719731862196a092a032a0a94098409740914043a761a5a67597a387a375a392a390a3 box27686_7_gram741_run32_eq (box27686_7_gram741_run64_eq))

def box27686_7_gram741 : Tree 12 := .close 70 0x7691976197317621914096b898b661a5967596a375a390a3a693987321739143769295626352957153719731862196a092a032a0a94098409740914043a761a5a67597a387a375a392a390a3a273827352732173a65391436352605282a184715371a051a3415031403132a0a94084a743a775a390a3a27352732173a07287a1a471a3716371537143717031
private theorem box27686_7_gram741_checked : box27686_7_gram741.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram739_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram741_run (by decide +kernel)

def box27686_7_gram739 : Tree 12 := .split 23 0x637232a0a9409840914075a380a3a273a0515041403132a084a743a754715371a34143a787a375a3a273a0737031 1 7 (-76084880933175) box27686_7_gram740 box27686_7_gram741
private theorem box27686_7_gram739_checked : box27686_7_gram739.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram735_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram739_run box27686_7_gram739_left_eq box27686_7_gram739_right_eq box27686_7_gram740_checked box27686_7_gram741_checked

def box27686_7_gram735 : Tree 12 := .split 8 0x92309541a341327087a1a47143717031 3 7 (24322323144044) box27686_7_gram736 box27686_7_gram739
private theorem box27686_7_gram735_checked : box27686_7_gram735.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram725_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram735_run box27686_7_gram735_left_eq box27686_7_gram735_right_eq box27686_7_gram736_checked box27686_7_gram739_checked

def box27686_7_gram725 : Tree 12 := .split 1 0xa931 1 7 (-87828585099818) box27686_7_gram726 box27686_7_gram735
private theorem box27686_7_gram725_checked : box27686_7_gram725.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram724_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram725_run box27686_7_gram725_left_eq box27686_7_gram725_right_eq box27686_7_gram726_checked box27686_7_gram735_checked

private def box27686_7_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram724_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_7_gram742_run0 : Option (Grid 12) := box27686_7_gram742_run0Rows.map Grid.ofRows
private theorem box27686_7_gram742_run0_eq : (box27686_7_gram724_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_7_gram742_run0 := by decide +kernel

private theorem box27686_7_gram742_run : box27686_7_gram724_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_7_gram742_run0 :=
  box27686_7_gram742_run0_eq

def box27686_7_gram742 : Tree 12 := .close 1 0xa031
private theorem box27686_7_gram742_checked : box27686_7_gram742.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram724_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram742_run (by decide +kernel)

def box27686_7_gram724 : Tree 12 := .split 2 0x437575a3 1 10 (181778218432959) box27686_7_gram725 box27686_7_gram742
theorem box27686_7_gram724_checked : box27686_7_gram724.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram723_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram724_run box27686_7_gram724_left_eq box27686_7_gram724_right_eq box27686_7_gram725_checked box27686_7_gram742_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
