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
private def box27686_31_gram2316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2315_left.bind (run row27686Orientation.signs 6 0x321021303210213032717531))).map Grid.toRows)
private def box27686_31_gram2316_run0 : Option (Grid 12) := box27686_31_gram2316_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2316_run0_eq : (box27686_31_gram2315_left.bind (run row27686Orientation.signs 6 0x321021303210213032717531)) = box27686_31_gram2316_run0 := by decide +kernel

private theorem box27686_31_gram2316_run : box27686_31_gram2315_left.bind (run row27686Orientation.signs 6 0x321021303210213032717531) = box27686_31_gram2316_run0 :=
  box27686_31_gram2316_run0_eq

private def box27686_31_gram2316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2316_run0 0 0 1 10 (164880669269076) false).map Grid.toRows)
private def box27686_31_gram2316_left : Option (Grid 12) := box27686_31_gram2316_leftRows.map Grid.ofRows
private theorem box27686_31_gram2316_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2316_run0 0 0 1 10 (164880669269076) false = box27686_31_gram2316_left := by decide +kernel

private def box27686_31_gram2316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2316_run0 0 0 1 10 (164880669269076) true).map Grid.toRows)
private def box27686_31_gram2316_right : Option (Grid 12) := box27686_31_gram2316_rightRows.map Grid.ofRows
private theorem box27686_31_gram2316_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2316_run0 0 0 1 10 (164880669269076) true = box27686_31_gram2316_right := by decide +kernel

private theorem box27686_31_gram2317_run : box27686_31_gram2316_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2316_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2316_left

private def box27686_31_gram2317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2316_left 0 0 3 7 (58565922233445) false).map Grid.toRows)
private def box27686_31_gram2317_left : Option (Grid 12) := box27686_31_gram2317_leftRows.map Grid.ofRows
private theorem box27686_31_gram2317_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2316_left 0 0 3 7 (58565922233445) false = box27686_31_gram2317_left := by decide +kernel

private def box27686_31_gram2317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2316_left 0 0 3 7 (58565922233445) true).map Grid.toRows)
private def box27686_31_gram2317_right : Option (Grid 12) := box27686_31_gram2317_rightRows.map Grid.ofRows
private theorem box27686_31_gram2317_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2316_left 0 0 3 7 (58565922233445) true = box27686_31_gram2317_right := by decide +kernel

private def box27686_31_gram2318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2317_left.bind (run row27686Orientation.signs 2 0x95419173))).map Grid.toRows)
private def box27686_31_gram2318_run0 : Option (Grid 12) := box27686_31_gram2318_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2318_run0_eq : (box27686_31_gram2317_left.bind (run row27686Orientation.signs 2 0x95419173)) = box27686_31_gram2318_run0 := by decide +kernel

private theorem box27686_31_gram2318_run : box27686_31_gram2317_left.bind (run row27686Orientation.signs 2 0x95419173) = box27686_31_gram2318_run0 :=
  box27686_31_gram2318_run0_eq

private def box27686_31_gram2318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2318_run0 0 0 1 7 (-145295781848664) false).map Grid.toRows)
private def box27686_31_gram2318_left : Option (Grid 12) := box27686_31_gram2318_leftRows.map Grid.ofRows
private theorem box27686_31_gram2318_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2318_run0 0 0 1 7 (-145295781848664) false = box27686_31_gram2318_left := by decide +kernel

private def box27686_31_gram2318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2318_run0 0 0 1 7 (-145295781848664) true).map Grid.toRows)
private def box27686_31_gram2318_right : Option (Grid 12) := box27686_31_gram2318_rightRows.map Grid.ofRows
private theorem box27686_31_gram2318_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2318_run0 0 0 1 7 (-145295781848664) true = box27686_31_gram2318_right := by decide +kernel

private def box27686_31_gram2319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2318_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_31_gram2319_run0 : Option (Grid 12) := box27686_31_gram2319_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2319_run0_eq : (box27686_31_gram2318_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_31_gram2319_run0 := by decide +kernel

private theorem box27686_31_gram2319_run : box27686_31_gram2318_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_31_gram2319_run0 :=
  box27686_31_gram2319_run0_eq

def box27686_31_gram2319 : Tree 12 := .close 1 0x3271
private theorem box27686_31_gram2319_checked : box27686_31_gram2319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2318_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2319_run (by decide +kernel)

private def box27686_31_gram2320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2318_right.bind (run row27686Orientation.signs 4 0xa974437197417031))).map Grid.toRows)
private def box27686_31_gram2320_run0 : Option (Grid 12) := box27686_31_gram2320_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2320_run0_eq : (box27686_31_gram2318_right.bind (run row27686Orientation.signs 4 0xa974437197417031)) = box27686_31_gram2320_run0 := by decide +kernel

private theorem box27686_31_gram2320_run : box27686_31_gram2318_right.bind (run row27686Orientation.signs 4 0xa974437197417031) = box27686_31_gram2320_run0 :=
  box27686_31_gram2320_run0_eq

private def box27686_31_gram2320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2320_run0 0 0 1 10 (142471575078895) false).map Grid.toRows)
private def box27686_31_gram2320_left : Option (Grid 12) := box27686_31_gram2320_leftRows.map Grid.ofRows
private theorem box27686_31_gram2320_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2320_run0 0 0 1 10 (142471575078895) false = box27686_31_gram2320_left := by decide +kernel

private def box27686_31_gram2320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2320_run0 0 0 1 10 (142471575078895) true).map Grid.toRows)
private def box27686_31_gram2320_right : Option (Grid 12) := box27686_31_gram2320_rightRows.map Grid.ofRows
private theorem box27686_31_gram2320_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2320_run0 0 0 1 10 (142471575078895) true = box27686_31_gram2320_right := by decide +kernel

private def box27686_31_gram2321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2320_left.bind (run row27686Orientation.signs 8 0xa34140314351a051507375a154a1a471))).map Grid.toRows)
private def box27686_31_gram2321_run0 : Option (Grid 12) := box27686_31_gram2321_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2321_run0_eq : (box27686_31_gram2320_left.bind (run row27686Orientation.signs 8 0xa34140314351a051507375a154a1a471)) = box27686_31_gram2321_run0 := by decide +kernel

private theorem box27686_31_gram2321_run : box27686_31_gram2320_left.bind (run row27686Orientation.signs 8 0xa34140314351a051507375a154a1a471) = box27686_31_gram2321_run0 :=
  box27686_31_gram2321_run0_eq

private def box27686_31_gram2321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2321_run0 0 0 3 7 (40401273372838) false).map Grid.toRows)
private def box27686_31_gram2321_left : Option (Grid 12) := box27686_31_gram2321_leftRows.map Grid.ofRows
private theorem box27686_31_gram2321_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2321_run0 0 0 3 7 (40401273372838) false = box27686_31_gram2321_left := by decide +kernel

private def box27686_31_gram2321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2321_run0 0 0 3 7 (40401273372838) true).map Grid.toRows)
private def box27686_31_gram2321_right : Option (Grid 12) := box27686_31_gram2321_rightRows.map Grid.ofRows
private theorem box27686_31_gram2321_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2321_run0 0 0 3 7 (40401273372838) true = box27686_31_gram2321_right := by decide +kernel

private def box27686_31_gram2322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2321_left.bind (run row27686Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box27686_31_gram2322_run0 : Option (Grid 12) := box27686_31_gram2322_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2322_run0_eq : (box27686_31_gram2321_left.bind (run row27686Orientation.signs 1 0x87a3)) = box27686_31_gram2322_run0 := by decide +kernel

private theorem box27686_31_gram2322_run : box27686_31_gram2321_left.bind (run row27686Orientation.signs 1 0x87a3) = box27686_31_gram2322_run0 :=
  box27686_31_gram2322_run0_eq

private def box27686_31_gram2322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2322_run0 0 0 1 7 (-131358136765112) false).map Grid.toRows)
private def box27686_31_gram2322_left : Option (Grid 12) := box27686_31_gram2322_leftRows.map Grid.ofRows
private theorem box27686_31_gram2322_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2322_run0 0 0 1 7 (-131358136765112) false = box27686_31_gram2322_left := by decide +kernel

private def box27686_31_gram2322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2322_run0 0 0 1 7 (-131358136765112) true).map Grid.toRows)
private def box27686_31_gram2322_right : Option (Grid 12) := box27686_31_gram2322_rightRows.map Grid.ofRows
private theorem box27686_31_gram2322_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2322_run0 0 0 1 7 (-131358136765112) true = box27686_31_gram2322_right := by decide +kernel

private def box27686_31_gram2323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2322_left.bind (run row27686Orientation.signs 32 0x941040a940a590a450a4a094917497a3a9839073a3415431403198a0a4909870a9409740a37587a375a380a3a983a073907353714351a341403198709740a3759173807375a1a47154715371437175317031))).map Grid.toRows)
private def box27686_31_gram2323_run0 : Option (Grid 12) := box27686_31_gram2323_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2323_run0_eq : (box27686_31_gram2322_left.bind (run row27686Orientation.signs 32 0x941040a940a590a450a4a094917497a3a9839073a3415431403198a0a4909870a9409740a37587a375a380a3a983a073907353714351a341403198709740a3759173807375a1a47154715371437175317031)) = box27686_31_gram2323_run0 := by decide +kernel

private def box27686_31_gram2323_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2323_run0.bind (run row27686Orientation.signs 9 0x941040a940a590a450a4a094917497a3a983))).map Grid.toRows)
private def box27686_31_gram2323_run32 : Option (Grid 12) := box27686_31_gram2323_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2323_run32_eq : (box27686_31_gram2323_run0.bind (run row27686Orientation.signs 9 0x941040a940a590a450a4a094917497a3a983)) = box27686_31_gram2323_run32 := by decide +kernel

private theorem box27686_31_gram2323_run : box27686_31_gram2322_left.bind (run row27686Orientation.signs 41 0x941040a940a590a450a4a094917497a3a9839073a3415431403198a0a4909870a9409740a37587a375a380a3a983a073907353714351a341403198709740a3759173807375a1a47154715371437175317031) = box27686_31_gram2323_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x941040a940a590a450a4a094917497a3a9839073a3415431403198a0a4909870a9409740a37587a375a380a3a983a073907353714351a341403198709740a3759173807375a1a47154715371437175317031 box27686_31_gram2323_run0_eq (box27686_31_gram2323_run32_eq)

def box27686_31_gram2323 : Tree 12 := .close 41 0x941040a940a590a450a4a094917497a3a9839073a3415431403198a0a4909870a9409740a37587a375a380a3a983a073907353714351a341403198709740a3759173807375a1a47154715371437175317031
private theorem box27686_31_gram2323_checked : box27686_31_gram2323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2322_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2323_run (by decide +kernel)

private def box27686_31_gram2324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2322_right.bind (run row27686Orientation.signs 31 0x8793984084a7879384939073984084a78793849380739840974084a78793849398a39073a940974087a380a3a0737051a3414031507375a1a47143717031))).map Grid.toRows)
private def box27686_31_gram2324_run0 : Option (Grid 12) := box27686_31_gram2324_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2324_run0_eq : (box27686_31_gram2322_right.bind (run row27686Orientation.signs 31 0x8793984084a7879384939073984084a78793849380739840974084a78793849398a39073a940974087a380a3a0737051a3414031507375a1a47143717031)) = box27686_31_gram2324_run0 := by decide +kernel

private theorem box27686_31_gram2324_run : box27686_31_gram2322_right.bind (run row27686Orientation.signs 31 0x8793984084a7879384939073984084a78793849380739840974084a78793849398a39073a940974087a380a3a0737051a3414031507375a1a47143717031) = box27686_31_gram2324_run0 :=
  box27686_31_gram2324_run0_eq

private def box27686_31_gram2324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2324_run0 0 0 1 10 (131267027983804) false).map Grid.toRows)
private def box27686_31_gram2324_left : Option (Grid 12) := box27686_31_gram2324_leftRows.map Grid.ofRows
private theorem box27686_31_gram2324_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2324_run0 0 0 1 10 (131267027983804) false = box27686_31_gram2324_left := by decide +kernel

private def box27686_31_gram2324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2324_run0 0 0 1 10 (131267027983804) true).map Grid.toRows)
private def box27686_31_gram2324_right : Option (Grid 12) := box27686_31_gram2324_rightRows.map Grid.ofRows
private theorem box27686_31_gram2324_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2324_run0 0 0 1 10 (131267027983804) true = box27686_31_gram2324_right := by decide +kernel

private def box27686_31_gram2325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2324_left.bind (run row27686Orientation.signs 4 0xa094a983a471a341))).map Grid.toRows)
private def box27686_31_gram2325_run0 : Option (Grid 12) := box27686_31_gram2325_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2325_run0_eq : (box27686_31_gram2324_left.bind (run row27686Orientation.signs 4 0xa094a983a471a341)) = box27686_31_gram2325_run0 := by decide +kernel

private theorem box27686_31_gram2325_run : box27686_31_gram2324_left.bind (run row27686Orientation.signs 4 0xa094a983a471a341) = box27686_31_gram2325_run0 :=
  box27686_31_gram2325_run0_eq

def box27686_31_gram2325 : Tree 12 := .close 4 0xa094a983a471a341
private theorem box27686_31_gram2325_checked : box27686_31_gram2325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2324_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2325_run (by decide +kernel)

private def box27686_31_gram2326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2324_right.bind (run row27686Orientation.signs 15 0xa09490a3a983a341a49090a3a9839873a073a341a94087a3a471a051a341))).map Grid.toRows)
private def box27686_31_gram2326_run0 : Option (Grid 12) := box27686_31_gram2326_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2326_run0_eq : (box27686_31_gram2324_right.bind (run row27686Orientation.signs 15 0xa09490a3a983a341a49090a3a9839873a073a341a94087a3a471a051a341)) = box27686_31_gram2326_run0 := by decide +kernel

private theorem box27686_31_gram2326_run : box27686_31_gram2324_right.bind (run row27686Orientation.signs 15 0xa09490a3a983a341a49090a3a9839873a073a341a94087a3a471a051a341) = box27686_31_gram2326_run0 :=
  box27686_31_gram2326_run0_eq

def box27686_31_gram2326 : Tree 12 := .close 15 0xa09490a3a983a341a49090a3a9839873a073a341a94087a3a471a051a341
private theorem box27686_31_gram2326_checked : box27686_31_gram2326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2324_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2326_run (by decide +kernel)

def box27686_31_gram2324 : Tree 12 := .split 31 0x8793984084a7879384939073984084a78793849380739840974084a78793849398a39073a940974087a380a3a0737051a3414031507375a1a47143717031 1 10 (131267027983804) box27686_31_gram2325 box27686_31_gram2326
private theorem box27686_31_gram2324_checked : box27686_31_gram2324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2322_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2324_run box27686_31_gram2324_left_eq box27686_31_gram2324_right_eq box27686_31_gram2325_checked box27686_31_gram2326_checked

def box27686_31_gram2322 : Tree 12 := .split 1 0x87a3 1 7 (-131358136765112) box27686_31_gram2323 box27686_31_gram2324
private theorem box27686_31_gram2322_checked : box27686_31_gram2322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2321_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2322_run box27686_31_gram2322_left_eq box27686_31_gram2322_right_eq box27686_31_gram2323_checked box27686_31_gram2324_checked

private def box27686_31_gram2327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2321_right.bind (run row27686Orientation.signs 32 0x61a575a3a27354714371a341a62161a5a375a27376324351a34171327032a47154714351a621632153212130321061a5713275a152a15471a6212130321061a5a2737132a6212130321021303210a375a2736173a341213063203210602121305371437132717531))).map Grid.toRows)
private def box27686_31_gram2327_run0 : Option (Grid 12) := box27686_31_gram2327_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2327_run0_eq : (box27686_31_gram2321_right.bind (run row27686Orientation.signs 32 0x61a575a3a27354714371a341a62161a5a375a27376324351a34171327032a47154714351a621632153212130321061a5713275a152a15471a6212130321061a5a2737132a6212130321021303210a375a2736173a341213063203210602121305371437132717531)) = box27686_31_gram2327_run0 := by decide +kernel

private def box27686_31_gram2327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2327_run0.bind (run row27686Orientation.signs 20 0x61a575a3a27354714371a341a62161a5a375a27376324351a34171327032a47154714351a6216321))).map Grid.toRows)
private def box27686_31_gram2327_run32 : Option (Grid 12) := box27686_31_gram2327_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2327_run32_eq : (box27686_31_gram2327_run0.bind (run row27686Orientation.signs 20 0x61a575a3a27354714371a341a62161a5a375a27376324351a34171327032a47154714351a6216321)) = box27686_31_gram2327_run32 := by decide +kernel

private theorem box27686_31_gram2327_run : box27686_31_gram2321_right.bind (run row27686Orientation.signs 52 0x61a575a3a27354714371a341a62161a5a375a27376324351a34171327032a47154714351a621632153212130321061a5713275a152a15471a6212130321061a5a2737132a6212130321021303210a375a2736173a341213063203210602121305371437132717531) = box27686_31_gram2327_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x61a575a3a27354714371a341a62161a5a375a27376324351a34171327032a47154714351a621632153212130321061a5713275a152a15471a6212130321061a5a2737132a6212130321021303210a375a2736173a341213063203210602121305371437132717531 box27686_31_gram2327_run0_eq (box27686_31_gram2327_run32_eq)

private def box27686_31_gram2327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2327_run32 0 0 1 7 (-130975004205133) false).map Grid.toRows)
private def box27686_31_gram2327_left : Option (Grid 12) := box27686_31_gram2327_leftRows.map Grid.ofRows
private theorem box27686_31_gram2327_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2327_run32 0 0 1 7 (-130975004205133) false = box27686_31_gram2327_left := by decide +kernel

private def box27686_31_gram2327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2327_run32 0 0 1 7 (-130975004205133) true).map Grid.toRows)
private def box27686_31_gram2327_right : Option (Grid 12) := box27686_31_gram2327_rightRows.map Grid.ofRows
private theorem box27686_31_gram2327_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2327_run32 0 0 1 7 (-130975004205133) true = box27686_31_gram2327_right := by decide +kernel

private def box27686_31_gram2328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2327_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_31_gram2328_run0 : Option (Grid 12) := box27686_31_gram2328_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2328_run0_eq : (box27686_31_gram2327_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_31_gram2328_run0 := by decide +kernel

private theorem box27686_31_gram2328_run : box27686_31_gram2327_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_31_gram2328_run0 :=
  box27686_31_gram2328_run0_eq

def box27686_31_gram2328 : Tree 12 := .close 2 0xa7517531
private theorem box27686_31_gram2328_checked : box27686_31_gram2328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2327_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2328_run (by decide +kernel)

private def box27686_31_gram2329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2327_right.bind (run row27686Orientation.signs 32 0x98b698a3a9839673a341862176216321a940974086b961a5a37598a397a375a382a3a4938193a98398739673a2738273a073907391434351a3414031a621762163219870a940974061a5a37587a380a3a273a073907354715371a45143517051a34154314031a621974061a5a37575a1a471547153714371435170314031a621))).map Grid.toRows)
private def box27686_31_gram2329_run0 : Option (Grid 12) := box27686_31_gram2329_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2329_run0_eq : (box27686_31_gram2327_right.bind (run row27686Orientation.signs 32 0x98b698a3a9839673a341862176216321a940974086b961a5a37598a397a375a382a3a4938193a98398739673a2738273a073907391434351a3414031a621762163219870a940974061a5a37587a380a3a273a073907354715371a45143517051a34154314031a621974061a5a37575a1a471547153714371435170314031a621)) = box27686_31_gram2329_run0 := by decide +kernel

private def box27686_31_gram2329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2329_run0.bind (run row27686Orientation.signs 32 0x98b698a3a9839673a341862176216321a940974086b961a5a37598a397a375a382a3a4938193a98398739673a2738273a073907391434351a3414031a6217621))).map Grid.toRows)
private def box27686_31_gram2329_run32 : Option (Grid 12) := box27686_31_gram2329_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2329_run32_eq : (box27686_31_gram2329_run0.bind (run row27686Orientation.signs 32 0x98b698a3a9839673a341862176216321a940974086b961a5a37598a397a375a382a3a4938193a98398739673a2738273a073907391434351a3414031a6217621)) = box27686_31_gram2329_run32 := by decide +kernel

private theorem box27686_31_gram2329_run : box27686_31_gram2327_right.bind (run row27686Orientation.signs 64 0x98b698a3a9839673a341862176216321a940974086b961a5a37598a397a375a382a3a4938193a98398739673a2738273a073907391434351a3414031a621762163219870a940974061a5a37587a380a3a273a073907354715371a45143517051a34154314031a621974061a5a37575a1a471547153714371435170314031a621) = box27686_31_gram2329_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x98b698a3a9839673a341862176216321a940974086b961a5a37598a397a375a382a3a4938193a98398739673a2738273a073907391434351a3414031a621762163219870a940974061a5a37587a380a3a273a073907354715371a45143517051a34154314031a621974061a5a37575a1a471547153714371435170314031a621 box27686_31_gram2329_run0_eq (box27686_31_gram2329_run32_eq)

def box27686_31_gram2329 : Tree 12 := .close 64 0x98b698a3a9839673a341862176216321a940974086b961a5a37598a397a375a382a3a4938193a98398739673a2738273a073907391434351a3414031a621762163219870a940974061a5a37587a380a3a273a073907354715371a45143517051a34154314031a621974061a5a37575a1a471547153714371435170314031a621
private theorem box27686_31_gram2329_checked : box27686_31_gram2329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2327_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2329_run (by decide +kernel)

def box27686_31_gram2327 : Tree 12 := .split 52 0x61a575a3a27354714371a341a62161a5a375a27376324351a34171327032a47154714351a621632153212130321061a5713275a152a15471a6212130321061a5a2737132a6212130321021303210a375a2736173a341213063203210602121305371437132717531 1 7 (-130975004205133) box27686_31_gram2328 box27686_31_gram2329
private theorem box27686_31_gram2327_checked : box27686_31_gram2327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2321_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2327_run box27686_31_gram2327_left_eq box27686_31_gram2327_right_eq box27686_31_gram2328_checked box27686_31_gram2329_checked

def box27686_31_gram2321 : Tree 12 := .split 8 0xa34140314351a051507375a154a1a471 3 7 (40401273372838) box27686_31_gram2322 box27686_31_gram2327
private theorem box27686_31_gram2321_checked : box27686_31_gram2321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2320_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2321_run box27686_31_gram2321_left_eq box27686_31_gram2321_right_eq box27686_31_gram2322_checked box27686_31_gram2327_checked

private def box27686_31_gram2330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2320_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471))).map Grid.toRows)
private def box27686_31_gram2330_run0 : Option (Grid 12) := box27686_31_gram2330_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2330_run0_eq : (box27686_31_gram2320_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471)) = box27686_31_gram2330_run0 := by decide +kernel

private theorem box27686_31_gram2330_run : box27686_31_gram2320_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471) = box27686_31_gram2330_run0 :=
  box27686_31_gram2330_run0_eq

private def box27686_31_gram2330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2330_run0 0 0 3 7 (37122501193867) false).map Grid.toRows)
private def box27686_31_gram2330_left : Option (Grid 12) := box27686_31_gram2330_leftRows.map Grid.ofRows
private theorem box27686_31_gram2330_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2330_run0 0 0 3 7 (37122501193867) false = box27686_31_gram2330_left := by decide +kernel

private def box27686_31_gram2330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2330_run0 0 0 3 7 (37122501193867) true).map Grid.toRows)
private def box27686_31_gram2330_right : Option (Grid 12) := box27686_31_gram2330_rightRows.map Grid.ofRows
private theorem box27686_31_gram2330_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2330_run0 0 0 3 7 (37122501193867) true = box27686_31_gram2330_right := by decide +kernel

private def box27686_31_gram2331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2330_left.bind (run row27686Orientation.signs 5 0x98a3a940403187a3a073))).map Grid.toRows)
private def box27686_31_gram2331_run0 : Option (Grid 12) := box27686_31_gram2331_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2331_run0_eq : (box27686_31_gram2330_left.bind (run row27686Orientation.signs 5 0x98a3a940403187a3a073)) = box27686_31_gram2331_run0 := by decide +kernel

private theorem box27686_31_gram2331_run : box27686_31_gram2330_left.bind (run row27686Orientation.signs 5 0x98a3a940403187a3a073) = box27686_31_gram2331_run0 :=
  box27686_31_gram2331_run0_eq

private def box27686_31_gram2331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2331_run0 0 0 1 7 (-131358136765112) false).map Grid.toRows)
private def box27686_31_gram2331_left : Option (Grid 12) := box27686_31_gram2331_leftRows.map Grid.ofRows
private theorem box27686_31_gram2331_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2331_run0 0 0 1 7 (-131358136765112) false = box27686_31_gram2331_left := by decide +kernel

private def box27686_31_gram2331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2331_run0 0 0 1 7 (-131358136765112) true).map Grid.toRows)
private def box27686_31_gram2331_right : Option (Grid 12) := box27686_31_gram2331_rightRows.map Grid.ofRows
private theorem box27686_31_gram2331_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2331_run0 0 0 1 7 (-131358136765112) true = box27686_31_gram2331_right := by decide +kernel

private def box27686_31_gram2332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2331_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_31_gram2332_run0 : Option (Grid 12) := box27686_31_gram2332_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2332_run0_eq : (box27686_31_gram2331_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_31_gram2332_run0 := by decide +kernel

private theorem box27686_31_gram2332_run : box27686_31_gram2331_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_31_gram2332_run0 :=
  box27686_31_gram2332_run0_eq

def box27686_31_gram2332 : Tree 12 := .close 2 0x71a57531
private theorem box27686_31_gram2332_checked : box27686_31_gram2332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2331_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2332_run (by decide +kernel)

private def box27686_31_gram2333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2331_right.bind (run row27686Orientation.signs 32 0xb39887939873907397408793907340319740907343515431547153717051503175a353719840974084a787a375a3849353717051a3414031984084a784938073507375a1a47143717031))).map Grid.toRows)
private def box27686_31_gram2333_run0 : Option (Grid 12) := box27686_31_gram2333_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2333_run0_eq : (box27686_31_gram2331_right.bind (run row27686Orientation.signs 32 0xb39887939873907397408793907340319740907343515431547153717051503175a353719840974084a787a375a3849353717051a3414031984084a784938073507375a1a47143717031)) = box27686_31_gram2333_run0 := by decide +kernel

private def box27686_31_gram2333_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2333_run0.bind (run row27686Orientation.signs 5 0xb3988793987390739740))).map Grid.toRows)
private def box27686_31_gram2333_run32 : Option (Grid 12) := box27686_31_gram2333_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2333_run32_eq : (box27686_31_gram2333_run0.bind (run row27686Orientation.signs 5 0xb3988793987390739740)) = box27686_31_gram2333_run32 := by decide +kernel

private theorem box27686_31_gram2333_run : box27686_31_gram2331_right.bind (run row27686Orientation.signs 37 0xb39887939873907397408793907340319740907343515431547153717051503175a353719840974084a787a375a3849353717051a3414031984084a784938073507375a1a47143717031) = box27686_31_gram2333_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xb39887939873907397408793907340319740907343515431547153717051503175a353719840974084a787a375a3849353717051a3414031984084a784938073507375a1a47143717031 box27686_31_gram2333_run0_eq (box27686_31_gram2333_run32_eq)

private def box27686_31_gram2333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2333_run32 0 0 1 10 (153676122173985) false).map Grid.toRows)
private def box27686_31_gram2333_left : Option (Grid 12) := box27686_31_gram2333_leftRows.map Grid.ofRows
private theorem box27686_31_gram2333_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2333_run32 0 0 1 10 (153676122173985) false = box27686_31_gram2333_left := by decide +kernel

private def box27686_31_gram2333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2333_run32 0 0 1 10 (153676122173985) true).map Grid.toRows)
private def box27686_31_gram2333_right : Option (Grid 12) := box27686_31_gram2333_rightRows.map Grid.ofRows
private theorem box27686_31_gram2333_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2333_run32 0 0 1 10 (153676122173985) true = box27686_31_gram2333_right := by decide +kernel

private def box27686_31_gram2334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2333_left.bind (run row27686Orientation.signs 6 0xa341974070a3a471a051a341))).map Grid.toRows)
private def box27686_31_gram2334_run0 : Option (Grid 12) := box27686_31_gram2334_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2334_run0_eq : (box27686_31_gram2333_left.bind (run row27686Orientation.signs 6 0xa341974070a3a471a051a341)) = box27686_31_gram2334_run0 := by decide +kernel

private theorem box27686_31_gram2334_run : box27686_31_gram2333_left.bind (run row27686Orientation.signs 6 0xa341974070a3a471a051a341) = box27686_31_gram2334_run0 :=
  box27686_31_gram2334_run0_eq

private def box27686_31_gram2334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2334_run0 0 0 3 7 (29679562853049) false).map Grid.toRows)
private def box27686_31_gram2334_left : Option (Grid 12) := box27686_31_gram2334_leftRows.map Grid.ofRows
private theorem box27686_31_gram2334_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2334_run0 0 0 3 7 (29679562853049) false = box27686_31_gram2334_left := by decide +kernel

private def box27686_31_gram2334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2334_run0 0 0 3 7 (29679562853049) true).map Grid.toRows)
private def box27686_31_gram2334_right : Option (Grid 12) := box27686_31_gram2334_rightRows.map Grid.ofRows
private theorem box27686_31_gram2334_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2334_run0 0 0 3 7 (29679562853049) true = box27686_31_gram2334_right := by decide +kernel

private def box27686_31_gram2335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2334_left.bind (run row27686Orientation.signs 32 0xa152a251213052b6b265b573b273a2735273b732a34132a0a490b3a9a9b8b7a8b375b265b783ba739873b573a2735273b781537132a0b3a9b7a8b19875a38793ba83b183a273917332a0a9409740b3a9b39887a38193a9839873a27391739073a3414031a940974087a3a073907343717031))).map Grid.toRows)
private def box27686_31_gram2335_run0 : Option (Grid 12) := box27686_31_gram2335_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2335_run0_eq : (box27686_31_gram2334_left.bind (run row27686Orientation.signs 32 0xa152a251213052b6b265b573b273a2735273b732a34132a0a490b3a9a9b8b7a8b375b265b783ba739873b573a2735273b781537132a0b3a9b7a8b19875a38793ba83b183a273917332a0a9409740b3a9b39887a38193a9839873a27391739073a3414031a940974087a3a073907343717031)) = box27686_31_gram2335_run0 := by decide +kernel

private def box27686_31_gram2335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2335_run0.bind (run row27686Orientation.signs 25 0xa152a251213052b6b265b573b273a2735273b732a34132a0a490b3a9a9b8b7a8b375b265b783ba739873b573a2735273b781))).map Grid.toRows)
private def box27686_31_gram2335_run32 : Option (Grid 12) := box27686_31_gram2335_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2335_run32_eq : (box27686_31_gram2335_run0.bind (run row27686Orientation.signs 25 0xa152a251213052b6b265b573b273a2735273b732a34132a0a490b3a9a9b8b7a8b375b265b783ba739873b573a2735273b781)) = box27686_31_gram2335_run32 := by decide +kernel

private theorem box27686_31_gram2335_run : box27686_31_gram2334_left.bind (run row27686Orientation.signs 57 0xa152a251213052b6b265b573b273a2735273b732a34132a0a490b3a9a9b8b7a8b375b265b783ba739873b573a2735273b781537132a0b3a9b7a8b19875a38793ba83b183a273917332a0a9409740b3a9b39887a38193a9839873a27391739073a3414031a940974087a3a073907343717031) = box27686_31_gram2335_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0xa152a251213052b6b265b573b273a2735273b732a34132a0a490b3a9a9b8b7a8b375b265b783ba739873b573a2735273b781537132a0b3a9b7a8b19875a38793ba83b183a273917332a0a9409740b3a9b39887a38193a9839873a27391739073a3414031a940974087a3a073907343717031 box27686_31_gram2335_run0_eq (box27686_31_gram2335_run32_eq)

def box27686_31_gram2335 : Tree 12 := .close 57 0xa152a251213052b6b265b573b273a2735273b732a34132a0a490b3a9a9b8b7a8b375b265b783ba739873b573a2735273b781537132a0b3a9b7a8b19875a38793ba83b183a273917332a0a9409740b3a9b39887a38193a9839873a27391739073a3414031a940974087a3a073907343717031
private theorem box27686_31_gram2335_checked : box27686_31_gram2335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2334_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2335_run (by decide +kernel)

private def box27686_31_gram2336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2334_right.bind (run row27686Orientation.signs 11 0x907497a3a9834031a940a375437575a3537175317031))).map Grid.toRows)
private def box27686_31_gram2336_run0 : Option (Grid 12) := box27686_31_gram2336_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2336_run0_eq : (box27686_31_gram2334_right.bind (run row27686Orientation.signs 11 0x907497a3a9834031a940a375437575a3537175317031)) = box27686_31_gram2336_run0 := by decide +kernel

private theorem box27686_31_gram2336_run : box27686_31_gram2334_right.bind (run row27686Orientation.signs 11 0x907497a3a9834031a940a375437575a3537175317031) = box27686_31_gram2336_run0 :=
  box27686_31_gram2336_run0_eq

def box27686_31_gram2336 : Tree 12 := .close 11 0x907497a3a9834031a940a375437575a3537175317031
private theorem box27686_31_gram2336_checked : box27686_31_gram2336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2334_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2336_run (by decide +kernel)

def box27686_31_gram2334 : Tree 12 := .split 6 0xa341974070a3a471a051a341 3 7 (29679562853049) box27686_31_gram2335 box27686_31_gram2336
private theorem box27686_31_gram2334_checked : box27686_31_gram2334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2333_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2334_run box27686_31_gram2334_left_eq box27686_31_gram2334_right_eq box27686_31_gram2335_checked box27686_31_gram2336_checked

private def box27686_31_gram2337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2333_right.bind (run row27686Orientation.signs 32 0xb162b132b26132a02130b3a9a9b8b2a8b19891a561a5b175b7a39873b5739573a2738273b732ba818271b261a62132a0a94097402130b7a8b398b19891a561a5a675b265b18487a387938493b1938193ba83b7839873b5739573a27352739173a0739073a6536352537173517031403132a0a94097406320b7a8b3a8b39884a791a5437587a375a370a38793ba83b78398739573a2735273a0739073547153717351a3414031602132a0a9409740b3a861a5437587a375a370a3a273a07354a1a471a051a341))).map Grid.toRows)
private def box27686_31_gram2337_run0 : Option (Grid 12) := box27686_31_gram2337_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2337_run0_eq : (box27686_31_gram2333_right.bind (run row27686Orientation.signs 32 0xb162b132b26132a02130b3a9a9b8b2a8b19891a561a5b175b7a39873b5739573a2738273b732ba818271b261a62132a0a94097402130b7a8b398b19891a561a5a675b265b18487a387938493b1938193ba83b7839873b5739573a27352739173a0739073a6536352537173517031403132a0a94097406320b7a8b3a8b39884a791a5437587a375a370a38793ba83b78398739573a2735273a0739073547153717351a3414031602132a0a9409740b3a861a5437587a375a370a3a273a07354a1a471a051a341)) = box27686_31_gram2337_run0 := by decide +kernel

private def box27686_31_gram2337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2337_run0.bind (run row27686Orientation.signs 32 0xb162b132b26132a02130b3a9a9b8b2a8b19891a561a5b175b7a39873b5739573a2738273b732ba818271b261a62132a0a94097402130b7a8b398b19891a561a5a675b265b18487a387938493b1938193ba83b7839873b5739573a27352739173a0739073a6536352537173517031403132a0a94097406320b7a8b3a8b39884a791a5437587a3))).map Grid.toRows)
private def box27686_31_gram2337_run32 : Option (Grid 12) := box27686_31_gram2337_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2337_run32_eq : (box27686_31_gram2337_run0.bind (run row27686Orientation.signs 32 0xb162b132b26132a02130b3a9a9b8b2a8b19891a561a5b175b7a39873b5739573a2738273b732ba818271b261a62132a0a94097402130b7a8b398b19891a561a5a675b265b18487a387938493b1938193ba83b7839873b5739573a27352739173a0739073a6536352537173517031403132a0a94097406320b7a8b3a8b39884a791a5437587a3)) = box27686_31_gram2337_run32 := by decide +kernel

private def box27686_31_gram2337_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2337_run32.bind (run row27686Orientation.signs 32 0xb162b132b26132a02130b3a9a9b8b2a8b19891a561a5b175b7a39873b5739573a2738273b732ba818271b261a62132a0a94097402130b7a8b398b19891a561a5a675b265b184))).map Grid.toRows)
private def box27686_31_gram2337_run64 : Option (Grid 12) := box27686_31_gram2337_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2337_run64_eq : (box27686_31_gram2337_run32.bind (run row27686Orientation.signs 32 0xb162b132b26132a02130b3a9a9b8b2a8b19891a561a5b175b7a39873b5739573a2738273b732ba818271b261a62132a0a94097402130b7a8b398b19891a561a5a675b265b184)) = box27686_31_gram2337_run64 := by decide +kernel

private def box27686_31_gram2337_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2337_run64.bind (run row27686Orientation.signs 3 0xb162b132b261))).map Grid.toRows)
private def box27686_31_gram2337_run96 : Option (Grid 12) := box27686_31_gram2337_run96Rows.map Grid.ofRows
private theorem box27686_31_gram2337_run96_eq : (box27686_31_gram2337_run64.bind (run row27686Orientation.signs 3 0xb162b132b261)) = box27686_31_gram2337_run96 := by decide +kernel

private theorem box27686_31_gram2337_run : box27686_31_gram2333_right.bind (run row27686Orientation.signs 99 0xb162b132b26132a02130b3a9a9b8b2a8b19891a561a5b175b7a39873b5739573a2738273b732ba818271b261a62132a0a94097402130b7a8b398b19891a561a5a675b265b18487a387938493b1938193ba83b7839873b5739573a27352739173a0739073a6536352537173517031403132a0a94097406320b7a8b3a8b39884a791a5437587a375a370a38793ba83b78398739573a2735273a0739073547153717351a3414031602132a0a9409740b3a861a5437587a375a370a3a273a07354a1a471a051a341) = box27686_31_gram2337_run96 :=
  run_from_eq row27686Orientation.signs 32 67 0xb162b132b26132a02130b3a9a9b8b2a8b19891a561a5b175b7a39873b5739573a2738273b732ba818271b261a62132a0a94097402130b7a8b398b19891a561a5a675b265b18487a387938493b1938193ba83b7839873b5739573a27352739173a0739073a6536352537173517031403132a0a94097406320b7a8b3a8b39884a791a5437587a375a370a38793ba83b78398739573a2735273a0739073547153717351a3414031602132a0a9409740b3a861a5437587a375a370a3a273a07354a1a471a051a341 box27686_31_gram2337_run0_eq (run_from_eq row27686Orientation.signs 32 35 0xb162b132b26132a02130b3a9a9b8b2a8b19891a561a5b175b7a39873b5739573a2738273b732ba818271b261a62132a0a94097402130b7a8b398b19891a561a5a675b265b18487a387938493b1938193ba83b7839873b5739573a27352739173a0739073a6536352537173517031403132a0a94097406320b7a8b3a8b39884a791a5437587a3 box27686_31_gram2337_run32_eq (run_from_eq row27686Orientation.signs 32 3 0xb162b132b26132a02130b3a9a9b8b2a8b19891a561a5b175b7a39873b5739573a2738273b732ba818271b261a62132a0a94097402130b7a8b398b19891a561a5a675b265b184 box27686_31_gram2337_run64_eq (box27686_31_gram2337_run96_eq)))

def box27686_31_gram2337 : Tree 12 := .close 99 0xb162b132b26132a02130b3a9a9b8b2a8b19891a561a5b175b7a39873b5739573a2738273b732ba818271b261a62132a0a94097402130b7a8b398b19891a561a5a675b265b18487a387938493b1938193ba83b7839873b5739573a27352739173a0739073a6536352537173517031403132a0a94097406320b7a8b3a8b39884a791a5437587a375a370a38793ba83b78398739573a2735273a0739073547153717351a3414031602132a0a9409740b3a861a5437587a375a370a3a273a07354a1a471a051a341
private theorem box27686_31_gram2337_checked : box27686_31_gram2337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2333_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2337_run (by decide +kernel)

def box27686_31_gram2333 : Tree 12 := .split 37 0xb39887939873907397408793907340319740907343515431547153717051503175a353719840974084a787a375a3849353717051a3414031984084a784938073507375a1a47143717031 1 10 (153676122173985) box27686_31_gram2334 box27686_31_gram2337
private theorem box27686_31_gram2333_checked : box27686_31_gram2333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2331_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2333_run box27686_31_gram2333_left_eq box27686_31_gram2333_right_eq box27686_31_gram2334_checked box27686_31_gram2337_checked

def box27686_31_gram2331 : Tree 12 := .split 5 0x98a3a940403187a3a073 1 7 (-131358136765112) box27686_31_gram2332 box27686_31_gram2333
private theorem box27686_31_gram2331_checked : box27686_31_gram2331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2330_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2331_run box27686_31_gram2331_left_eq box27686_31_gram2331_right_eq box27686_31_gram2332_checked box27686_31_gram2333_checked

private def box27686_31_gram2338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2330_right.bind (run row27686Orientation.signs 4 0x753171a575a37531))).map Grid.toRows)
private def box27686_31_gram2338_run0 : Option (Grid 12) := box27686_31_gram2338_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2338_run0_eq : (box27686_31_gram2330_right.bind (run row27686Orientation.signs 4 0x753171a575a37531)) = box27686_31_gram2338_run0 := by decide +kernel

private theorem box27686_31_gram2338_run : box27686_31_gram2330_right.bind (run row27686Orientation.signs 4 0x753171a575a37531) = box27686_31_gram2338_run0 :=
  box27686_31_gram2338_run0_eq

def box27686_31_gram2338 : Tree 12 := .close 4 0x753171a575a37531
private theorem box27686_31_gram2338_checked : box27686_31_gram2338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2330_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2338_run (by decide +kernel)

def box27686_31_gram2330 : Tree 12 := .split 4 0xa341435154a1a471 3 7 (37122501193867) box27686_31_gram2331 box27686_31_gram2338
private theorem box27686_31_gram2330_checked : box27686_31_gram2330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2320_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2330_run box27686_31_gram2330_left_eq box27686_31_gram2330_right_eq box27686_31_gram2331_checked box27686_31_gram2338_checked

def box27686_31_gram2320 : Tree 12 := .split 4 0xa974437197417031 1 10 (142471575078895) box27686_31_gram2321 box27686_31_gram2330
private theorem box27686_31_gram2320_checked : box27686_31_gram2320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2318_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2320_run box27686_31_gram2320_left_eq box27686_31_gram2320_right_eq box27686_31_gram2321_checked box27686_31_gram2330_checked

def box27686_31_gram2318 : Tree 12 := .split 2 0x95419173 1 7 (-145295781848664) box27686_31_gram2319 box27686_31_gram2320
private theorem box27686_31_gram2318_checked : box27686_31_gram2318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2317_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2318_run box27686_31_gram2318_left_eq box27686_31_gram2318_right_eq box27686_31_gram2319_checked box27686_31_gram2320_checked

private def box27686_31_gram2339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2317_right.bind (run row27686Orientation.signs 4 0x71a5713232717531))).map Grid.toRows)
private def box27686_31_gram2339_run0 : Option (Grid 12) := box27686_31_gram2339_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2339_run0_eq : (box27686_31_gram2317_right.bind (run row27686Orientation.signs 4 0x71a5713232717531)) = box27686_31_gram2339_run0 := by decide +kernel

private theorem box27686_31_gram2339_run : box27686_31_gram2317_right.bind (run row27686Orientation.signs 4 0x71a5713232717531) = box27686_31_gram2339_run0 :=
  box27686_31_gram2339_run0_eq

def box27686_31_gram2339 : Tree 12 := .close 4 0x71a5713232717531
private theorem box27686_31_gram2339_checked : box27686_31_gram2339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2317_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2339_run (by decide +kernel)

def box27686_31_gram2317 : Tree 12 := .split 0 0x0 3 7 (58565922233445) box27686_31_gram2318 box27686_31_gram2339
private theorem box27686_31_gram2317_checked : box27686_31_gram2317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2316_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2317_run box27686_31_gram2317_left_eq box27686_31_gram2317_right_eq box27686_31_gram2318_checked box27686_31_gram2339_checked

private def box27686_31_gram2340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2316_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_31_gram2340_run0 : Option (Grid 12) := box27686_31_gram2340_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2340_run0_eq : (box27686_31_gram2316_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_31_gram2340_run0 := by decide +kernel

private theorem box27686_31_gram2340_run : box27686_31_gram2316_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_31_gram2340_run0 :=
  box27686_31_gram2340_run0_eq

def box27686_31_gram2340 : Tree 12 := .close 1 0xa031
private theorem box27686_31_gram2340_checked : box27686_31_gram2340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2316_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2340_run (by decide +kernel)

def box27686_31_gram2316 : Tree 12 := .split 6 0x321021303210213032717531 1 10 (164880669269076) box27686_31_gram2317 box27686_31_gram2340
theorem box27686_31_gram2316_checked : box27686_31_gram2316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2315_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2316_run box27686_31_gram2316_left_eq box27686_31_gram2316_right_eq box27686_31_gram2317_checked box27686_31_gram2340_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
