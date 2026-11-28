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
private def box27686_5_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram817_left.bind (run row27686Orientation.signs 2 0x95415471))).map Grid.toRows)
private def box27686_5_gram818_run0 : Option (Grid 12) := box27686_5_gram818_run0Rows.map Grid.ofRows
private theorem box27686_5_gram818_run0_eq : (box27686_5_gram817_left.bind (run row27686Orientation.signs 2 0x95415471)) = box27686_5_gram818_run0 := by decide +kernel

private theorem box27686_5_gram818_run : box27686_5_gram817_left.bind (run row27686Orientation.signs 2 0x95415471) = box27686_5_gram818_run0 :=
  box27686_5_gram818_run0_eq

private def box27686_5_gram818_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram818_run0 0 0 1 10 (134169114948800) false).map Grid.toRows)
private def box27686_5_gram818_left : Option (Grid 12) := box27686_5_gram818_leftRows.map Grid.ofRows
private theorem box27686_5_gram818_left_eq : splitChild? row27686Orientation.signs box27686_5_gram818_run0 0 0 1 10 (134169114948800) false = box27686_5_gram818_left := by decide +kernel

private def box27686_5_gram818_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram818_run0 0 0 1 10 (134169114948800) true).map Grid.toRows)
private def box27686_5_gram818_right : Option (Grid 12) := box27686_5_gram818_rightRows.map Grid.ofRows
private theorem box27686_5_gram818_right_eq : splitChild? row27686Orientation.signs box27686_5_gram818_run0 0 0 1 10 (134169114948800) true = box27686_5_gram818_right := by decide +kernel

private def box27686_5_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram818_left.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
private def box27686_5_gram819_run0 : Option (Grid 12) := box27686_5_gram819_run0Rows.map Grid.ofRows
private theorem box27686_5_gram819_run0_eq : (box27686_5_gram818_left.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_5_gram819_run0 := by decide +kernel

private theorem box27686_5_gram819_run : box27686_5_gram818_left.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_5_gram819_run0 :=
  box27686_5_gram819_run0_eq

private def box27686_5_gram819_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram819_run0 0 0 3 7 (71905870424373) false).map Grid.toRows)
private def box27686_5_gram819_left : Option (Grid 12) := box27686_5_gram819_leftRows.map Grid.ofRows
private theorem box27686_5_gram819_left_eq : splitChild? row27686Orientation.signs box27686_5_gram819_run0 0 0 3 7 (71905870424373) false = box27686_5_gram819_left := by decide +kernel

private def box27686_5_gram819_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram819_run0 0 0 3 7 (71905870424373) true).map Grid.toRows)
private def box27686_5_gram819_right : Option (Grid 12) := box27686_5_gram819_rightRows.map Grid.ofRows
private theorem box27686_5_gram819_right_eq : splitChild? row27686Orientation.signs box27686_5_gram819_run0 0 0 3 7 (71905870424373) true = box27686_5_gram819_right := by decide +kernel

private theorem box27686_5_gram820_run : box27686_5_gram819_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram819_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram819_left

private def box27686_5_gram820_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram819_left 0 0 1 7 (-51654193053204) false).map Grid.toRows)
private def box27686_5_gram820_left : Option (Grid 12) := box27686_5_gram820_leftRows.map Grid.ofRows
private theorem box27686_5_gram820_left_eq : splitChild? row27686Orientation.signs box27686_5_gram819_left 0 0 1 7 (-51654193053204) false = box27686_5_gram820_left := by decide +kernel

private def box27686_5_gram820_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram819_left 0 0 1 7 (-51654193053204) true).map Grid.toRows)
private def box27686_5_gram820_right : Option (Grid 12) := box27686_5_gram820_rightRows.map Grid.ofRows
private theorem box27686_5_gram820_right_eq : splitChild? row27686Orientation.signs box27686_5_gram819_left 0 0 1 7 (-51654193053204) true = box27686_5_gram820_right := by decide +kernel

private def box27686_5_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram820_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b781b398b198b1938193917387419840b39884a7b794b18491749783807387a18741819398408471874184a09140849352738073987197314031327087a3a073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_5_gram821_run0 : Option (Grid 12) := box27686_5_gram821_run0Rows.map Grid.ofRows
private theorem box27686_5_gram821_run0_eq : (box27686_5_gram820_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b781b398b198b1938193917387419840b39884a7b794b18491749783807387a18741819398408471874184a09140849352738073987197314031327087a3a073914375a1a471a37143717031)) = box27686_5_gram821_run0 := by decide +kernel

private def box27686_5_gram821_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram821_run0.bind (run row27686Orientation.signs 9 0x52b6b573b273b781b398b198b19381939173))).map Grid.toRows)
private def box27686_5_gram821_run32 : Option (Grid 12) := box27686_5_gram821_run32Rows.map Grid.ofRows
private theorem box27686_5_gram821_run32_eq : (box27686_5_gram821_run0.bind (run row27686Orientation.signs 9 0x52b6b573b273b781b398b198b19381939173)) = box27686_5_gram821_run32 := by decide +kernel

private theorem box27686_5_gram821_run : box27686_5_gram820_left.bind (run row27686Orientation.signs 41 0x52b6b573b273b781b398b198b1938193917387419840b39884a7b794b18491749783807387a18741819398408471874184a09140849352738073987197314031327087a3a073914375a1a471a37143717031) = box27686_5_gram821_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x52b6b573b273b781b398b198b1938193917387419840b39884a7b794b18491749783807387a18741819398408471874184a09140849352738073987197314031327087a3a073914375a1a471a37143717031 box27686_5_gram821_run0_eq (box27686_5_gram821_run32_eq)

def box27686_5_gram821 : Tree 12 := .close 41 0x52b6b573b273b781b398b198b1938193917387419840b39884a7b794b18491749783807387a18741819398408471874184a09140849352738073987197314031327087a3a073914375a1a471a37143717031
private theorem box27686_5_gram821_checked : box27686_5_gram821.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram820_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram821_run (by decide +kernel)

private def box27686_5_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram820_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718671762196b861a58193978376a2a6218621984061a5a62184a061a58273807387a1a62161a58493a653635291406320a2735273217360729871537197314031327087a3a0739143a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_5_gram822_run0 : Option (Grid 12) := box27686_5_gram822_run0Rows.map Grid.ofRows
private theorem box27686_5_gram822_run0_eq : (box27686_5_gram820_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718671762196b861a58193978376a2a6218621984061a5a62184a061a58273807387a1a62161a58493a653635291406320a2735273217360729871537197314031327087a3a0739143a07275a1a471a37143717031)) = box27686_5_gram822_run0 := by decide +kernel

private def box27686_5_gram822_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram822_run0.bind (run row27686Orientation.signs 16 0x63b996b8b39898b6637596718671762196b861a58193978376a2a62186219840))).map Grid.toRows)
private def box27686_5_gram822_run32 : Option (Grid 12) := box27686_5_gram822_run32Rows.map Grid.ofRows
private theorem box27686_5_gram822_run32_eq : (box27686_5_gram822_run0.bind (run row27686Orientation.signs 16 0x63b996b8b39898b6637596718671762196b861a58193978376a2a62186219840)) = box27686_5_gram822_run32 := by decide +kernel

private theorem box27686_5_gram822_run : box27686_5_gram820_right.bind (run row27686Orientation.signs 48 0x63b996b8b39898b6637596718671762196b861a58193978376a2a6218621984061a5a62184a061a58273807387a1a62161a58493a653635291406320a2735273217360729871537197314031327087a3a0739143a07275a1a471a37143717031) = box27686_5_gram822_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x63b996b8b39898b6637596718671762196b861a58193978376a2a6218621984061a5a62184a061a58273807387a1a62161a58493a653635291406320a2735273217360729871537197314031327087a3a0739143a07275a1a471a37143717031 box27686_5_gram822_run0_eq (box27686_5_gram822_run32_eq)

def box27686_5_gram822 : Tree 12 := .close 48 0x63b996b8b39898b6637596718671762196b861a58193978376a2a6218621984061a5a62184a061a58273807387a1a62161a58493a653635291406320a2735273217360729871537197314031327087a3a0739143a07275a1a471a37143717031
private theorem box27686_5_gram822_checked : box27686_5_gram822.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram820_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram822_run (by decide +kernel)

def box27686_5_gram820 : Tree 12 := .split 0 0x0 1 7 (-51654193053204) box27686_5_gram821 box27686_5_gram822
private theorem box27686_5_gram820_checked : box27686_5_gram820.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram819_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram820_run box27686_5_gram820_left_eq box27686_5_gram820_right_eq box27686_5_gram821_checked box27686_5_gram822_checked

private def box27686_5_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram819_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_5_gram823_run0 : Option (Grid 12) := box27686_5_gram823_run0Rows.map Grid.ofRows
private theorem box27686_5_gram823_run0_eq : (box27686_5_gram819_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_5_gram823_run0 := by decide +kernel

private theorem box27686_5_gram823_run : box27686_5_gram819_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_5_gram823_run0 :=
  box27686_5_gram823_run0_eq

private def box27686_5_gram823_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram823_run0 0 0 1 7 (-51654193053204) false).map Grid.toRows)
private def box27686_5_gram823_left : Option (Grid 12) := box27686_5_gram823_leftRows.map Grid.ofRows
private theorem box27686_5_gram823_left_eq : splitChild? row27686Orientation.signs box27686_5_gram823_run0 0 0 1 7 (-51654193053204) false = box27686_5_gram823_left := by decide +kernel

private def box27686_5_gram823_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram823_run0 0 0 1 7 (-51654193053204) true).map Grid.toRows)
private def box27686_5_gram823_right : Option (Grid 12) := box27686_5_gram823_rightRows.map Grid.ofRows
private theorem box27686_5_gram823_right_eq : splitChild? row27686Orientation.signs box27686_5_gram823_run0 0 0 1 7 (-51654193053204) true = box27686_5_gram823_right := by decide +kernel

private def box27686_5_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram823_left.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b562b781b28187418490218032709840b398b19884a782a77094b1849174b2a39783b1838273807387a187419031b79084909840b398b0988193b083917390319840b39884a791749783807387a18741984084938193984398a084a0a940a273527380734031327084a787a3a0739143a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_5_gram824_run0 : Option (Grid 12) := box27686_5_gram824_run0Rows.map Grid.ofRows
private theorem box27686_5_gram824_run0_eq : (box27686_5_gram823_left.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b562b781b28187418490218032709840b398b19884a782a77094b1849174b2a39783b1838273807387a187419031b79084909840b398b0988193b083917390319840b39884a791749783807387a18741984084938193984398a084a0a940a273527380734031327084a787a3a0739143a07275a1a471a37143717031)) = box27686_5_gram824_run0 := by decide +kernel

private def box27686_5_gram824_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram824_run0.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b562b781b28187418490218032709840b398b19884a782a77094b1849174b2a39783b1838273807387a187419031b79084909840b398b0988193b083))).map Grid.toRows)
private def box27686_5_gram824_run32 : Option (Grid 12) := box27686_5_gram824_run32Rows.map Grid.ofRows
private theorem box27686_5_gram824_run32_eq : (box27686_5_gram824_run0.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b562b781b28187418490218032709840b398b19884a782a77094b1849174b2a39783b1838273807387a187419031b79084909840b398b0988193b083)) = box27686_5_gram824_run32 := by decide +kernel

private def box27686_5_gram824_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram824_run32.bind (run row27686Orientation.signs 3 0xb265b573b273))).map Grid.toRows)
private def box27686_5_gram824_run64 : Option (Grid 12) := box27686_5_gram824_run64Rows.map Grid.ofRows
private theorem box27686_5_gram824_run64_eq : (box27686_5_gram824_run32.bind (run row27686Orientation.signs 3 0xb265b573b273)) = box27686_5_gram824_run64 := by decide +kernel

private theorem box27686_5_gram824_run : box27686_5_gram823_left.bind (run row27686Orientation.signs 67 0xb265b573b2735273b753b562b781b28187418490218032709840b398b19884a782a77094b1849174b2a39783b1838273807387a187419031b79084909840b398b0988193b083917390319840b39884a791749783807387a18741984084938193984398a084a0a940a273527380734031327084a787a3a0739143a07275a1a471a37143717031) = box27686_5_gram824_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0xb265b573b2735273b753b562b781b28187418490218032709840b398b19884a782a77094b1849174b2a39783b1838273807387a187419031b79084909840b398b0988193b083917390319840b39884a791749783807387a18741984084938193984398a084a0a940a273527380734031327084a787a3a0739143a07275a1a471a37143717031 box27686_5_gram824_run0_eq (run_from_eq row27686Orientation.signs 32 3 0xb265b573b2735273b753b562b781b28187418490218032709840b398b19884a782a77094b1849174b2a39783b1838273807387a187419031b79084909840b398b0988193b083 box27686_5_gram824_run32_eq (box27686_5_gram824_run64_eq))

def box27686_5_gram824 : Tree 12 := .close 67 0xb265b573b2735273b753b562b781b28187418490218032709840b398b19884a782a77094b1849174b2a39783b1838273807387a187419031b79084909840b398b0988193b083917390319840b39884a791749783807387a18741984084938193984398a084a0a940a273527380734031327084a787a3a0739143a07275a1a471a37143717031
private theorem box27686_5_gram824_checked : box27686_5_gram824.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram823_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram824_run (by decide +kernel)

private def box27686_5_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram823_right.bind (run row27686Orientation.signs 23 0x81939840849384a0984063202173807353714031327084a787a3a0739143a072607287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_5_gram825_run0 : Option (Grid 12) := box27686_5_gram825_run0Rows.map Grid.ofRows
private theorem box27686_5_gram825_run0_eq : (box27686_5_gram823_right.bind (run row27686Orientation.signs 23 0x81939840849384a0984063202173807353714031327084a787a3a0739143a072607287a175a1a471a37143717031)) = box27686_5_gram825_run0 := by decide +kernel

private theorem box27686_5_gram825_run : box27686_5_gram823_right.bind (run row27686Orientation.signs 23 0x81939840849384a0984063202173807353714031327084a787a3a0739143a072607287a175a1a471a37143717031) = box27686_5_gram825_run0 :=
  box27686_5_gram825_run0_eq

private def box27686_5_gram825_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram825_run0 0 0 1 10 (122381268963715) false).map Grid.toRows)
private def box27686_5_gram825_left : Option (Grid 12) := box27686_5_gram825_leftRows.map Grid.ofRows
private theorem box27686_5_gram825_left_eq : splitChild? row27686Orientation.signs box27686_5_gram825_run0 0 0 1 10 (122381268963715) false = box27686_5_gram825_left := by decide +kernel

private def box27686_5_gram825_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram825_run0 0 0 1 10 (122381268963715) true).map Grid.toRows)
private def box27686_5_gram825_right : Option (Grid 12) := box27686_5_gram825_rightRows.map Grid.ofRows
private theorem box27686_5_gram825_right_eq : splitChild? row27686Orientation.signs box27686_5_gram825_run0 0 0 1 10 (122381268963715) true = box27686_5_gram825_right := by decide +kernel

private def box27686_5_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram825_left.bind (run row27686Orientation.signs 32 0xb17676856175b1658673b5737692618296728672b78185718741973192a08490a98086b963b9b398b19882a7b18491749783b183827380737692967287a1a05187419031503192a08490a9409840b39884938193917350738471537197319031918098409174b793a9839783a273a073807387a175a184a1a471a371))).map Grid.toRows)
private def box27686_5_gram826_run0 : Option (Grid 12) := box27686_5_gram826_run0Rows.map Grid.ofRows
private theorem box27686_5_gram826_run0_eq : (box27686_5_gram825_left.bind (run row27686Orientation.signs 32 0xb17676856175b1658673b5737692618296728672b78185718741973192a08490a98086b963b9b398b19882a7b18491749783b183827380737692967287a1a05187419031503192a08490a9409840b39884938193917350738471537197319031918098409174b793a9839783a273a073807387a175a184a1a471a371)) = box27686_5_gram826_run0 := by decide +kernel

private def box27686_5_gram826_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram826_run0.bind (run row27686Orientation.signs 30 0xb17676856175b1658673b5737692618296728672b78185718741973192a08490a98086b963b9b398b19882a7b18491749783b1838273807376929672))).map Grid.toRows)
private def box27686_5_gram826_run32 : Option (Grid 12) := box27686_5_gram826_run32Rows.map Grid.ofRows
private theorem box27686_5_gram826_run32_eq : (box27686_5_gram826_run0.bind (run row27686Orientation.signs 30 0xb17676856175b1658673b5737692618296728672b78185718741973192a08490a98086b963b9b398b19882a7b18491749783b1838273807376929672)) = box27686_5_gram826_run32 := by decide +kernel

private theorem box27686_5_gram826_run : box27686_5_gram825_left.bind (run row27686Orientation.signs 62 0xb17676856175b1658673b5737692618296728672b78185718741973192a08490a98086b963b9b398b19882a7b18491749783b183827380737692967287a1a05187419031503192a08490a9409840b39884938193917350738471537197319031918098409174b793a9839783a273a073807387a175a184a1a471a371) = box27686_5_gram826_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0xb17676856175b1658673b5737692618296728672b78185718741973192a08490a98086b963b9b398b19882a7b18491749783b183827380737692967287a1a05187419031503192a08490a9409840b39884938193917350738471537197319031918098409174b793a9839783a273a073807387a175a184a1a471a371 box27686_5_gram826_run0_eq (box27686_5_gram826_run32_eq)

def box27686_5_gram826 : Tree 12 := .close 62 0xb17676856175b1658673b5737692618296728672b78185718741973192a08490a98086b963b9b398b19882a7b18491749783b183827380737692967287a1a05187419031503192a08490a9409840b39884938193917350738471537197319031918098409174b793a9839783a273a073807387a175a184a1a471a371
private theorem box27686_5_gram826_checked : box27686_5_gram826.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram825_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram826_run (by decide +kernel)

private def box27686_5_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram825_right.bind (run row27686Orientation.signs 32 0x769196719761762196b861a59731a6218621984021a761a584938193a27382732173a6537653914363528471537132a043a782a7a2735273a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_5_gram827_run0 : Option (Grid 12) := box27686_5_gram827_run0Rows.map Grid.ofRows
private theorem box27686_5_gram827_run0_eq : (box27686_5_gram825_right.bind (run row27686Orientation.signs 32 0x769196719761762196b861a59731a6218621984021a761a584938193a27382732173a6537653914363528471537132a043a782a7a2735273a073807387a175a1a471a371)) = box27686_5_gram827_run0 := by decide +kernel

private def box27686_5_gram827_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram827_run0.bind (run row27686Orientation.signs 2 0x76919671))).map Grid.toRows)
private def box27686_5_gram827_run32 : Option (Grid 12) := box27686_5_gram827_run32Rows.map Grid.ofRows
private theorem box27686_5_gram827_run32_eq : (box27686_5_gram827_run0.bind (run row27686Orientation.signs 2 0x76919671)) = box27686_5_gram827_run32 := by decide +kernel

private theorem box27686_5_gram827_run : box27686_5_gram825_right.bind (run row27686Orientation.signs 34 0x769196719761762196b861a59731a6218621984021a761a584938193a27382732173a6537653914363528471537132a043a782a7a2735273a073807387a175a1a471a371) = box27686_5_gram827_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x769196719761762196b861a59731a6218621984021a761a584938193a27382732173a6537653914363528471537132a043a782a7a2735273a073807387a175a1a471a371 box27686_5_gram827_run0_eq (box27686_5_gram827_run32_eq)

def box27686_5_gram827 : Tree 12 := .close 34 0x769196719761762196b861a59731a6218621984021a761a584938193a27382732173a6537653914363528471537132a043a782a7a2735273a073807387a175a1a471a371
private theorem box27686_5_gram827_checked : box27686_5_gram827.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram825_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram827_run (by decide +kernel)

def box27686_5_gram825 : Tree 12 := .split 23 0x81939840849384a0984063202173807353714031327084a787a3a0739143a072607287a175a1a471a37143717031 1 10 (122381268963715) box27686_5_gram826 box27686_5_gram827
private theorem box27686_5_gram825_checked : box27686_5_gram825.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram823_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram825_run box27686_5_gram825_left_eq box27686_5_gram825_right_eq box27686_5_gram826_checked box27686_5_gram827_checked

def box27686_5_gram823 : Tree 12 := .split 1 0x9230 1 7 (-51654193053204) box27686_5_gram824 box27686_5_gram825
private theorem box27686_5_gram823_checked : box27686_5_gram823.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram819_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram823_run box27686_5_gram823_left_eq box27686_5_gram823_right_eq box27686_5_gram824_checked box27686_5_gram825_checked

def box27686_5_gram819 : Tree 12 := .split 3 0x43a7a471a371 3 7 (71905870424373) box27686_5_gram820 box27686_5_gram823
private theorem box27686_5_gram819_checked : box27686_5_gram819.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram818_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram819_run box27686_5_gram819_left_eq box27686_5_gram819_right_eq box27686_5_gram820_checked box27686_5_gram823_checked

private def box27686_5_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram818_right.bind (run row27686Orientation.signs 2 0x923061a5))).map Grid.toRows)
private def box27686_5_gram828_run0 : Option (Grid 12) := box27686_5_gram828_run0Rows.map Grid.ofRows
private theorem box27686_5_gram828_run0_eq : (box27686_5_gram818_right.bind (run row27686Orientation.signs 2 0x923061a5)) = box27686_5_gram828_run0 := by decide +kernel

private theorem box27686_5_gram828_run : box27686_5_gram818_right.bind (run row27686Orientation.signs 2 0x923061a5) = box27686_5_gram828_run0 :=
  box27686_5_gram828_run0_eq

private def box27686_5_gram828_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram828_run0 0 0 3 7 (71905870424373) false).map Grid.toRows)
private def box27686_5_gram828_left : Option (Grid 12) := box27686_5_gram828_leftRows.map Grid.ofRows
private theorem box27686_5_gram828_left_eq : splitChild? row27686Orientation.signs box27686_5_gram828_run0 0 0 3 7 (71905870424373) false = box27686_5_gram828_left := by decide +kernel

private def box27686_5_gram828_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram828_run0 0 0 3 7 (71905870424373) true).map Grid.toRows)
private def box27686_5_gram828_right : Option (Grid 12) := box27686_5_gram828_rightRows.map Grid.ofRows
private theorem box27686_5_gram828_right_eq : splitChild? row27686Orientation.signs box27686_5_gram828_run0 0 0 3 7 (71905870424373) true = box27686_5_gram828_right := by decide +kernel

private def box27686_5_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram828_left.bind (run row27686Orientation.signs 3 0x3270a0727031))).map Grid.toRows)
private def box27686_5_gram829_run0 : Option (Grid 12) := box27686_5_gram829_run0Rows.map Grid.ofRows
private theorem box27686_5_gram829_run0_eq : (box27686_5_gram828_left.bind (run row27686Orientation.signs 3 0x3270a0727031)) = box27686_5_gram829_run0 := by decide +kernel

private theorem box27686_5_gram829_run : box27686_5_gram828_left.bind (run row27686Orientation.signs 3 0x3270a0727031) = box27686_5_gram829_run0 :=
  box27686_5_gram829_run0_eq

private def box27686_5_gram829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram829_run0 0 0 1 10 (145956960933885) false).map Grid.toRows)
private def box27686_5_gram829_left : Option (Grid 12) := box27686_5_gram829_leftRows.map Grid.ofRows
private theorem box27686_5_gram829_left_eq : splitChild? row27686Orientation.signs box27686_5_gram829_run0 0 0 1 10 (145956960933885) false = box27686_5_gram829_left := by decide +kernel

private def box27686_5_gram829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram829_run0 0 0 1 10 (145956960933885) true).map Grid.toRows)
private def box27686_5_gram829_right : Option (Grid 12) := box27686_5_gram829_rightRows.map Grid.ofRows
private theorem box27686_5_gram829_right_eq : splitChild? row27686Orientation.signs box27686_5_gram829_run0 0 0 1 10 (145956960933885) true = box27686_5_gram829_right := by decide +kernel

private def box27686_5_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram829_left.bind (run row27686Orientation.signs 6 0x403143a787a175a1a471a371))).map Grid.toRows)
private def box27686_5_gram830_run0 : Option (Grid 12) := box27686_5_gram830_run0Rows.map Grid.ofRows
private theorem box27686_5_gram830_run0_eq : (box27686_5_gram829_left.bind (run row27686Orientation.signs 6 0x403143a787a175a1a471a371)) = box27686_5_gram830_run0 := by decide +kernel

private theorem box27686_5_gram830_run : box27686_5_gram829_left.bind (run row27686Orientation.signs 6 0x403143a787a175a1a471a371) = box27686_5_gram830_run0 :=
  box27686_5_gram830_run0_eq

private def box27686_5_gram830_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram830_run0 0 0 1 7 (-51654193053204) false).map Grid.toRows)
private def box27686_5_gram830_left : Option (Grid 12) := box27686_5_gram830_leftRows.map Grid.ofRows
private theorem box27686_5_gram830_left_eq : splitChild? row27686Orientation.signs box27686_5_gram830_run0 0 0 1 7 (-51654193053204) false = box27686_5_gram830_left := by decide +kernel

private def box27686_5_gram830_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram830_run0 0 0 1 7 (-51654193053204) true).map Grid.toRows)
private def box27686_5_gram830_right : Option (Grid 12) := box27686_5_gram830_rightRows.map Grid.ofRows
private theorem box27686_5_gram830_right_eq : splitChild? row27686Orientation.signs box27686_5_gram830_run0 0 0 1 7 (-51654193053204) true = box27686_5_gram830_right := by decide +kernel

private def box27686_5_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram830_left.bind (run row27686Orientation.signs 32 0x96b898b696759671957186217621984082a761a58193827321738073a653769296726352874192a032a0a9409840974091408493a9839783a273527391439043637284715371a0519741503140313270984084a743a787a380a3a07350739143a07275a1a471a371537143717031))).map Grid.toRows)
private def box27686_5_gram831_run0 : Option (Grid 12) := box27686_5_gram831_run0Rows.map Grid.ofRows
private theorem box27686_5_gram831_run0_eq : (box27686_5_gram830_left.bind (run row27686Orientation.signs 32 0x96b898b696759671957186217621984082a761a58193827321738073a653769296726352874192a032a0a9409840974091408493a9839783a273527391439043637284715371a0519741503140313270984084a743a787a380a3a07350739143a07275a1a471a371537143717031)) = box27686_5_gram831_run0 := by decide +kernel

private def box27686_5_gram831_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram831_run0.bind (run row27686Orientation.signs 23 0x96b898b696759671957186217621984082a761a58193827321738073a653769296726352874192a032a0a9409840))).map Grid.toRows)
private def box27686_5_gram831_run32 : Option (Grid 12) := box27686_5_gram831_run32Rows.map Grid.ofRows
private theorem box27686_5_gram831_run32_eq : (box27686_5_gram831_run0.bind (run row27686Orientation.signs 23 0x96b898b696759671957186217621984082a761a58193827321738073a653769296726352874192a032a0a9409840)) = box27686_5_gram831_run32 := by decide +kernel

private theorem box27686_5_gram831_run : box27686_5_gram830_left.bind (run row27686Orientation.signs 55 0x96b898b696759671957186217621984082a761a58193827321738073a653769296726352874192a032a0a9409840974091408493a9839783a273527391439043637284715371a0519741503140313270984084a743a787a380a3a07350739143a07275a1a471a371537143717031) = box27686_5_gram831_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x96b898b696759671957186217621984082a761a58193827321738073a653769296726352874192a032a0a9409840974091408493a9839783a273527391439043637284715371a0519741503140313270984084a743a787a380a3a07350739143a07275a1a471a371537143717031 box27686_5_gram831_run0_eq (box27686_5_gram831_run32_eq)

def box27686_5_gram831 : Tree 12 := .close 55 0x96b898b696759671957186217621984082a761a58193827321738073a653769296726352874192a032a0a9409840974091408493a9839783a273527391439043637284715371a0519741503140313270984084a743a787a380a3a07350739143a07275a1a471a371537143717031
private theorem box27686_5_gram831_checked : box27686_5_gram831.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram830_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram831_run (by decide +kernel)

private def box27686_5_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram830_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759671957197318621762198a0a940914021a761a582a3a2738273817321738073a65376539543914390436352957154715371403132a0632043a7957487a3a2735273a0739143a072607287a175a1a4715471a3715371437197317031))).map Grid.toRows)
private def box27686_5_gram832_run0 : Option (Grid 12) := box27686_5_gram832_run0Rows.map Grid.ofRows
private theorem box27686_5_gram832_run0_eq : (box27686_5_gram830_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759671957197318621762198a0a940914021a761a582a3a2738273817321738073a65376539543914390436352957154715371403132a0632043a7957487a3a2735273a0739143a072607287a175a1a4715471a3715371437197317031)) = box27686_5_gram832_run0 := by decide +kernel

private def box27686_5_gram832_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram832_run0.bind (run row27686Orientation.signs 20 0x63b996b8b39898b6967563759671957197318621762198a0a940914021a761a582a3a27382738173))).map Grid.toRows)
private def box27686_5_gram832_run32 : Option (Grid 12) := box27686_5_gram832_run32Rows.map Grid.ofRows
private theorem box27686_5_gram832_run32_eq : (box27686_5_gram832_run0.bind (run row27686Orientation.signs 20 0x63b996b8b39898b6967563759671957197318621762198a0a940914021a761a582a3a27382738173)) = box27686_5_gram832_run32 := by decide +kernel

private theorem box27686_5_gram832_run : box27686_5_gram830_right.bind (run row27686Orientation.signs 52 0x63b996b8b39898b6967563759671957197318621762198a0a940914021a761a582a3a2738273817321738073a65376539543914390436352957154715371403132a0632043a7957487a3a2735273a0739143a072607287a175a1a4715471a3715371437197317031) = box27686_5_gram832_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x63b996b8b39898b6967563759671957197318621762198a0a940914021a761a582a3a2738273817321738073a65376539543914390436352957154715371403132a0632043a7957487a3a2735273a0739143a072607287a175a1a4715471a3715371437197317031 box27686_5_gram832_run0_eq (box27686_5_gram832_run32_eq)

def box27686_5_gram832 : Tree 12 := .close 52 0x63b996b8b39898b6967563759671957197318621762198a0a940914021a761a582a3a2738273817321738073a65376539543914390436352957154715371403132a0632043a7957487a3a2735273a0739143a072607287a175a1a4715471a3715371437197317031
private theorem box27686_5_gram832_checked : box27686_5_gram832.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram830_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram832_run (by decide +kernel)

def box27686_5_gram830 : Tree 12 := .split 6 0x403143a787a175a1a471a371 1 7 (-51654193053204) box27686_5_gram831 box27686_5_gram832
private theorem box27686_5_gram830_checked : box27686_5_gram830.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram829_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram830_run box27686_5_gram830_left_eq box27686_5_gram830_right_eq box27686_5_gram831_checked box27686_5_gram832_checked

private def box27686_5_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram829_right.bind (run row27686Orientation.signs 15 0x637232a0a273a051503132a05371a051403143a7a273507375a1a471a371))).map Grid.toRows)
private def box27686_5_gram833_run0 : Option (Grid 12) := box27686_5_gram833_run0Rows.map Grid.ofRows
private theorem box27686_5_gram833_run0_eq : (box27686_5_gram829_right.bind (run row27686Orientation.signs 15 0x637232a0a273a051503132a05371a051403143a7a273507375a1a471a371)) = box27686_5_gram833_run0 := by decide +kernel

private theorem box27686_5_gram833_run : box27686_5_gram829_right.bind (run row27686Orientation.signs 15 0x637232a0a273a051503132a05371a051403143a7a273507375a1a471a371) = box27686_5_gram833_run0 :=
  box27686_5_gram833_run0_eq

private def box27686_5_gram833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram833_run0 0 0 1 7 (-51654193053204) false).map Grid.toRows)
private def box27686_5_gram833_left : Option (Grid 12) := box27686_5_gram833_leftRows.map Grid.ofRows
private theorem box27686_5_gram833_left_eq : splitChild? row27686Orientation.signs box27686_5_gram833_run0 0 0 1 7 (-51654193053204) false = box27686_5_gram833_left := by decide +kernel

private def box27686_5_gram833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram833_run0 0 0 1 7 (-51654193053204) true).map Grid.toRows)
private def box27686_5_gram833_right : Option (Grid 12) := box27686_5_gram833_rightRows.map Grid.ofRows
private theorem box27686_5_gram833_right_eq : splitChild? row27686Orientation.signs box27686_5_gram833_run0 0 0 1 7 (-51654193053204) true = box27686_5_gram833_right := by decide +kernel

private def box27686_5_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram833_left.bind (run row27686Orientation.signs 32 0xa382a372826182a032a086b998b661a5967580a3a273a37296719571a05197415031a6218621762198a082a032a0a9409740914021a761a590a380a3a27321738073a65376539143a372635282a15371a05197415031403132a0a94043a721a7a67587a3a2735273a0739143a07275a1a471a371537143717031))).map Grid.toRows)
private def box27686_5_gram834_run0 : Option (Grid 12) := box27686_5_gram834_run0Rows.map Grid.ofRows
private theorem box27686_5_gram834_run0_eq : (box27686_5_gram833_left.bind (run row27686Orientation.signs 32 0xa382a372826182a032a086b998b661a5967580a3a273a37296719571a05197415031a6218621762198a082a032a0a9409740914021a761a590a380a3a27321738073a65376539143a372635282a15371a05197415031403132a0a94043a721a7a67587a3a2735273a0739143a07275a1a471a371537143717031)) = box27686_5_gram834_run0 := by decide +kernel

private def box27686_5_gram834_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram834_run0.bind (run row27686Orientation.signs 29 0xa382a372826182a032a086b998b661a5967580a3a273a37296719571a05197415031a6218621762198a082a032a0a9409740914021a761a590a3))).map Grid.toRows)
private def box27686_5_gram834_run32 : Option (Grid 12) := box27686_5_gram834_run32Rows.map Grid.ofRows
private theorem box27686_5_gram834_run32_eq : (box27686_5_gram834_run0.bind (run row27686Orientation.signs 29 0xa382a372826182a032a086b998b661a5967580a3a273a37296719571a05197415031a6218621762198a082a032a0a9409740914021a761a590a3)) = box27686_5_gram834_run32 := by decide +kernel

private theorem box27686_5_gram834_run : box27686_5_gram833_left.bind (run row27686Orientation.signs 61 0xa382a372826182a032a086b998b661a5967580a3a273a37296719571a05197415031a6218621762198a082a032a0a9409740914021a761a590a380a3a27321738073a65376539143a372635282a15371a05197415031403132a0a94043a721a7a67587a3a2735273a0739143a07275a1a471a371537143717031) = box27686_5_gram834_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0xa382a372826182a032a086b998b661a5967580a3a273a37296719571a05197415031a6218621762198a082a032a0a9409740914021a761a590a380a3a27321738073a65376539143a372635282a15371a05197415031403132a0a94043a721a7a67587a3a2735273a0739143a07275a1a471a371537143717031 box27686_5_gram834_run0_eq (box27686_5_gram834_run32_eq)

def box27686_5_gram834 : Tree 12 := .close 61 0xa382a372826182a032a086b998b661a5967580a3a273a37296719571a05197415031a6218621762198a082a032a0a9409740914021a761a590a380a3a27321738073a65376539143a372635282a15371a05197415031403132a0a94043a721a7a67587a3a2735273a0739143a07275a1a471a371537143717031
private theorem box27686_5_gram834_checked : box27686_5_gram834.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram833_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram834_run (by decide +kernel)

private def box27686_5_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram833_right.bind (run row27686Orientation.signs 28 0x817681a561a587a385a38573a672a3727621a3212130321021a761a587a3a273a372a62132a0213032a721a7a675a273a072a37153717031))).map Grid.toRows)
private def box27686_5_gram835_run0 : Option (Grid 12) := box27686_5_gram835_run0Rows.map Grid.ofRows
private theorem box27686_5_gram835_run0_eq : (box27686_5_gram833_right.bind (run row27686Orientation.signs 28 0x817681a561a587a385a38573a672a3727621a3212130321021a761a587a3a273a372a62132a0213032a721a7a675a273a072a37153717031)) = box27686_5_gram835_run0 := by decide +kernel

private theorem box27686_5_gram835_run : box27686_5_gram833_right.bind (run row27686Orientation.signs 28 0x817681a561a587a385a38573a672a3727621a3212130321021a761a587a3a273a372a62132a0213032a721a7a675a273a072a37153717031) = box27686_5_gram835_run0 :=
  box27686_5_gram835_run0_eq

def box27686_5_gram835 : Tree 12 := .close 28 0x817681a561a587a385a38573a672a3727621a3212130321021a761a587a3a273a372a62132a0213032a721a7a675a273a072a37153717031
private theorem box27686_5_gram835_checked : box27686_5_gram835.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram833_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram835_run (by decide +kernel)

def box27686_5_gram833 : Tree 12 := .split 15 0x637232a0a273a051503132a05371a051403143a7a273507375a1a471a371 1 7 (-51654193053204) box27686_5_gram834 box27686_5_gram835
private theorem box27686_5_gram833_checked : box27686_5_gram833.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram829_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram833_run box27686_5_gram833_left_eq box27686_5_gram833_right_eq box27686_5_gram834_checked box27686_5_gram835_checked

def box27686_5_gram829 : Tree 12 := .split 3 0x3270a0727031 1 10 (145956960933885) box27686_5_gram830 box27686_5_gram833
private theorem box27686_5_gram829_checked : box27686_5_gram829.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram828_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram829_run box27686_5_gram829_left_eq box27686_5_gram829_right_eq box27686_5_gram830_checked box27686_5_gram833_checked

private def box27686_5_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram828_right.bind (run row27686Orientation.signs 2 0xa0727031))).map Grid.toRows)
private def box27686_5_gram836_run0 : Option (Grid 12) := box27686_5_gram836_run0Rows.map Grid.ofRows
private theorem box27686_5_gram836_run0_eq : (box27686_5_gram828_right.bind (run row27686Orientation.signs 2 0xa0727031)) = box27686_5_gram836_run0 := by decide +kernel

private theorem box27686_5_gram836_run : box27686_5_gram828_right.bind (run row27686Orientation.signs 2 0xa0727031) = box27686_5_gram836_run0 :=
  box27686_5_gram836_run0_eq

private def box27686_5_gram836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram836_run0 0 0 1 10 (145956960933885) false).map Grid.toRows)
private def box27686_5_gram836_left : Option (Grid 12) := box27686_5_gram836_leftRows.map Grid.ofRows
private theorem box27686_5_gram836_left_eq : splitChild? row27686Orientation.signs box27686_5_gram836_run0 0 0 1 10 (145956960933885) false = box27686_5_gram836_left := by decide +kernel

private def box27686_5_gram836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram836_run0 0 0 1 10 (145956960933885) true).map Grid.toRows)
private def box27686_5_gram836_right : Option (Grid 12) := box27686_5_gram836_rightRows.map Grid.ofRows
private theorem box27686_5_gram836_right_eq : splitChild? row27686Orientation.signs box27686_5_gram836_run0 0 0 1 10 (145956960933885) true = box27686_5_gram836_right := by decide +kernel

private def box27686_5_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram836_left.bind (run row27686Orientation.signs 5 0x403143a775a1a471a371))).map Grid.toRows)
private def box27686_5_gram837_run0 : Option (Grid 12) := box27686_5_gram837_run0Rows.map Grid.ofRows
private theorem box27686_5_gram837_run0_eq : (box27686_5_gram836_left.bind (run row27686Orientation.signs 5 0x403143a775a1a471a371)) = box27686_5_gram837_run0 := by decide +kernel

private theorem box27686_5_gram837_run : box27686_5_gram836_left.bind (run row27686Orientation.signs 5 0x403143a775a1a471a371) = box27686_5_gram837_run0 :=
  box27686_5_gram837_run0_eq

private def box27686_5_gram837_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram837_run0 0 0 1 7 (-51654193053204) false).map Grid.toRows)
private def box27686_5_gram837_left : Option (Grid 12) := box27686_5_gram837_leftRows.map Grid.ofRows
private theorem box27686_5_gram837_left_eq : splitChild? row27686Orientation.signs box27686_5_gram837_run0 0 0 1 7 (-51654193053204) false = box27686_5_gram837_left := by decide +kernel

private def box27686_5_gram837_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram837_run0 0 0 1 7 (-51654193053204) true).map Grid.toRows)
private def box27686_5_gram837_right : Option (Grid 12) := box27686_5_gram837_rightRows.map Grid.ofRows
private theorem box27686_5_gram837_right_eq : splitChild? row27686Orientation.signs box27686_5_gram837_run0 0 0 1 7 (-51654193053204) true = box27686_5_gram837_right := by decide +kernel

private def box27686_5_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram837_left.bind (run row27686Orientation.signs 32 0xa165a693a983a3826182637276816371826186b996b8617576928621984086b996b882a761a52174978382738073967287a18741a621862184a092a042a021a0a940984082a72174819382738073769287a1a0518741503198a084a092a042a0a940974084938193a9839783a273807398439143904384715371a0515031403198a084a084903270a940984084a743a742a732a7a67587a380a3a0735073a07275a1a471a37153717031))).map Grid.toRows)
private def box27686_5_gram838_run0 : Option (Grid 12) := box27686_5_gram838_run0Rows.map Grid.ofRows
private theorem box27686_5_gram838_run0_eq : (box27686_5_gram837_left.bind (run row27686Orientation.signs 32 0xa165a693a983a3826182637276816371826186b996b8617576928621984086b996b882a761a52174978382738073967287a18741a621862184a092a042a021a0a940984082a72174819382738073769287a1a0518741503198a084a092a042a0a940974084938193a9839783a273807398439143904384715371a0515031403198a084a084903270a940984084a743a742a732a7a67587a380a3a0735073a07275a1a471a37153717031)) = box27686_5_gram838_run0 := by decide +kernel

private def box27686_5_gram838_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram838_run0.bind (run row27686Orientation.signs 32 0xa165a693a983a3826182637276816371826186b996b8617576928621984086b996b882a761a52174978382738073967287a18741a621862184a092a042a021a0a940984082a72174819382738073769287a1a0518741503198a084a092a042a0a940974084938193a983))).map Grid.toRows)
private def box27686_5_gram838_run32 : Option (Grid 12) := box27686_5_gram838_run32Rows.map Grid.ofRows
private theorem box27686_5_gram838_run32_eq : (box27686_5_gram838_run0.bind (run row27686Orientation.signs 32 0xa165a693a983a3826182637276816371826186b996b8617576928621984086b996b882a761a52174978382738073967287a18741a621862184a092a042a021a0a940984082a72174819382738073769287a1a0518741503198a084a092a042a0a940974084938193a983)) = box27686_5_gram838_run32 := by decide +kernel

private def box27686_5_gram838_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram838_run32.bind (run row27686Orientation.signs 21 0xa165a693a983a3826182637276816371826186b996b8617576928621984086b996b882a761a521749783))).map Grid.toRows)
private def box27686_5_gram838_run64 : Option (Grid 12) := box27686_5_gram838_run64Rows.map Grid.ofRows
private theorem box27686_5_gram838_run64_eq : (box27686_5_gram838_run32.bind (run row27686Orientation.signs 21 0xa165a693a983a3826182637276816371826186b996b8617576928621984086b996b882a761a521749783)) = box27686_5_gram838_run64 := by decide +kernel

private theorem box27686_5_gram838_run : box27686_5_gram837_left.bind (run row27686Orientation.signs 85 0xa165a693a983a3826182637276816371826186b996b8617576928621984086b996b882a761a52174978382738073967287a18741a621862184a092a042a021a0a940984082a72174819382738073769287a1a0518741503198a084a092a042a0a940974084938193a9839783a273807398439143904384715371a0515031403198a084a084903270a940984084a743a742a732a7a67587a380a3a0735073a07275a1a471a37153717031) = box27686_5_gram838_run64 :=
  run_from_eq row27686Orientation.signs 32 53 0xa165a693a983a3826182637276816371826186b996b8617576928621984086b996b882a761a52174978382738073967287a18741a621862184a092a042a021a0a940984082a72174819382738073769287a1a0518741503198a084a092a042a0a940974084938193a9839783a273807398439143904384715371a0515031403198a084a084903270a940984084a743a742a732a7a67587a380a3a0735073a07275a1a471a37153717031 box27686_5_gram838_run0_eq (run_from_eq row27686Orientation.signs 32 21 0xa165a693a983a3826182637276816371826186b996b8617576928621984086b996b882a761a52174978382738073967287a18741a621862184a092a042a021a0a940984082a72174819382738073769287a1a0518741503198a084a092a042a0a940974084938193a983 box27686_5_gram838_run32_eq (box27686_5_gram838_run64_eq))

def box27686_5_gram838 : Tree 12 := .close 85 0xa165a693a983a3826182637276816371826186b996b8617576928621984086b996b882a761a52174978382738073967287a18741a621862184a092a042a021a0a940984082a72174819382738073769287a1a0518741503198a084a092a042a0a940974084938193a9839783a273807398439143904384715371a0515031403198a084a084903270a940984084a743a742a732a7a67587a380a3a0735073a07275a1a471a37153717031
private theorem box27686_5_gram838_checked : box27686_5_gram838.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram837_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram838_run (by decide +kernel)

private def box27686_5_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram837_right.bind (run row27686Orientation.signs 32 0x98b6967598a3a98397839543a37296718671762198a032a0a94095402130321043a721a761a587a390a380a3a273a3729571a05197315031a62132a0a940213021a7a273914354715371a05150314031327043a732a75073a07275a1a471a371537143717031))).map Grid.toRows)
private def box27686_5_gram839_run0 : Option (Grid 12) := box27686_5_gram839_run0Rows.map Grid.ofRows
private theorem box27686_5_gram839_run0_eq : (box27686_5_gram837_right.bind (run row27686Orientation.signs 32 0x98b6967598a3a98397839543a37296718671762198a032a0a94095402130321043a721a761a587a390a380a3a273a3729571a05197315031a62132a0a940213021a7a273914354715371a05150314031327043a732a75073a07275a1a471a371537143717031)) = box27686_5_gram839_run0 := by decide +kernel

private def box27686_5_gram839_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram839_run0.bind (run row27686Orientation.signs 19 0x98b6967598a3a98397839543a37296718671762198a032a0a94095402130321043a721a761a5))).map Grid.toRows)
private def box27686_5_gram839_run32 : Option (Grid 12) := box27686_5_gram839_run32Rows.map Grid.ofRows
private theorem box27686_5_gram839_run32_eq : (box27686_5_gram839_run0.bind (run row27686Orientation.signs 19 0x98b6967598a3a98397839543a37296718671762198a032a0a94095402130321043a721a761a5)) = box27686_5_gram839_run32 := by decide +kernel

private theorem box27686_5_gram839_run : box27686_5_gram837_right.bind (run row27686Orientation.signs 51 0x98b6967598a3a98397839543a37296718671762198a032a0a94095402130321043a721a761a587a390a380a3a273a3729571a05197315031a62132a0a940213021a7a273914354715371a05150314031327043a732a75073a07275a1a471a371537143717031) = box27686_5_gram839_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x98b6967598a3a98397839543a37296718671762198a032a0a94095402130321043a721a761a587a390a380a3a273a3729571a05197315031a62132a0a940213021a7a273914354715371a05150314031327043a732a75073a07275a1a471a371537143717031 box27686_5_gram839_run0_eq (box27686_5_gram839_run32_eq)

def box27686_5_gram839 : Tree 12 := .close 51 0x98b6967598a3a98397839543a37296718671762198a032a0a94095402130321043a721a761a587a390a380a3a273a3729571a05197315031a62132a0a940213021a7a273914354715371a05150314031327043a732a75073a07275a1a471a371537143717031
private theorem box27686_5_gram839_checked : box27686_5_gram839.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram837_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram839_run (by decide +kernel)

def box27686_5_gram837 : Tree 12 := .split 5 0x403143a775a1a471a371 1 7 (-51654193053204) box27686_5_gram838 box27686_5_gram839
private theorem box27686_5_gram837_checked : box27686_5_gram837.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram836_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram837_run box27686_5_gram837_left_eq box27686_5_gram837_right_eq box27686_5_gram838_checked box27686_5_gram839_checked

private def box27686_5_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram836_right.bind (run row27686Orientation.signs 27 0x61a5a62161a576a2a62161a5a273a62132a0213021a761a5a27332a0a273a051503132a0a273537132a032a7a273a073507375a1a371))).map Grid.toRows)
private def box27686_5_gram840_run0 : Option (Grid 12) := box27686_5_gram840_run0Rows.map Grid.ofRows
private theorem box27686_5_gram840_run0_eq : (box27686_5_gram836_right.bind (run row27686Orientation.signs 27 0x61a5a62161a576a2a62161a5a273a62132a0213021a761a5a27332a0a273a051503132a0a273537132a032a7a273a073507375a1a371)) = box27686_5_gram840_run0 := by decide +kernel

private theorem box27686_5_gram840_run : box27686_5_gram836_right.bind (run row27686Orientation.signs 27 0x61a5a62161a576a2a62161a5a273a62132a0213021a761a5a27332a0a273a051503132a0a273537132a032a7a273a073507375a1a371) = box27686_5_gram840_run0 :=
  box27686_5_gram840_run0_eq

private def box27686_5_gram840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram840_run0 0 0 1 7 (-51654193053204) false).map Grid.toRows)
private def box27686_5_gram840_left : Option (Grid 12) := box27686_5_gram840_leftRows.map Grid.ofRows
private theorem box27686_5_gram840_left_eq : splitChild? row27686Orientation.signs box27686_5_gram840_run0 0 0 1 7 (-51654193053204) false = box27686_5_gram840_left := by decide +kernel

private def box27686_5_gram840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram840_run0 0 0 1 7 (-51654193053204) true).map Grid.toRows)
private def box27686_5_gram840_right : Option (Grid 12) := box27686_5_gram840_rightRows.map Grid.ofRows
private theorem box27686_5_gram840_right_eq : splitChild? row27686Orientation.signs box27686_5_gram840_run0 0 0 1 7 (-51654193053204) true = box27686_5_gram840_right := by decide +kernel

private def box27686_5_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram840_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375639496718671647153719731762198a0a94098402130321084a743a732a721a761a587a3a273a07380739143a07275a1a671a471a3714371a6517031762132a02130))).map Grid.toRows)
private def box27686_5_gram841_run0 : Option (Grid 12) := box27686_5_gram841_run0Rows.map Grid.ofRows
private theorem box27686_5_gram841_run0_eq : (box27686_5_gram840_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375639496718671647153719731762198a0a94098402130321084a743a732a721a761a587a3a273a07380739143a07275a1a671a471a3714371a6517031762132a02130)) = box27686_5_gram841_run0 := by decide +kernel

private def box27686_5_gram841_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram841_run0.bind (run row27686Orientation.signs 6 0x63b996b8b39898b663756394))).map Grid.toRows)
private def box27686_5_gram841_run32 : Option (Grid 12) := box27686_5_gram841_run32Rows.map Grid.ofRows
private theorem box27686_5_gram841_run32_eq : (box27686_5_gram841_run0.bind (run row27686Orientation.signs 6 0x63b996b8b39898b663756394)) = box27686_5_gram841_run32 := by decide +kernel

private theorem box27686_5_gram841_run : box27686_5_gram840_left.bind (run row27686Orientation.signs 38 0x63b996b8b39898b66375639496718671647153719731762198a0a94098402130321084a743a732a721a761a587a3a273a07380739143a07275a1a671a471a3714371a6517031762132a02130) = box27686_5_gram841_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x63b996b8b39898b66375639496718671647153719731762198a0a94098402130321084a743a732a721a761a587a3a273a07380739143a07275a1a671a471a3714371a6517031762132a02130 box27686_5_gram841_run0_eq (box27686_5_gram841_run32_eq)

def box27686_5_gram841 : Tree 12 := .close 38 0x63b996b8b39898b66375639496718671647153719731762198a0a94098402130321084a743a732a721a761a587a3a273a07380739143a07275a1a671a471a3714371a6517031762132a02130
private theorem box27686_5_gram841_checked : box27686_5_gram841.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram840_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram841_run (by decide +kernel)

private def box27686_5_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram840_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371))).map Grid.toRows)
private def box27686_5_gram842_run0 : Option (Grid 12) := box27686_5_gram842_run0Rows.map Grid.ofRows
private theorem box27686_5_gram842_run0_eq : (box27686_5_gram840_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371)) = box27686_5_gram842_run0 := by decide +kernel

private theorem box27686_5_gram842_run : box27686_5_gram840_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371) = box27686_5_gram842_run0 :=
  box27686_5_gram842_run0_eq

def box27686_5_gram842 : Tree 12 := .close 5 0x312032a721a7a273a371
private theorem box27686_5_gram842_checked : box27686_5_gram842.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram840_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram842_run (by decide +kernel)

def box27686_5_gram840 : Tree 12 := .split 27 0x61a5a62161a576a2a62161a5a273a62132a0213021a761a5a27332a0a273a051503132a0a273537132a032a7a273a073507375a1a371 1 7 (-51654193053204) box27686_5_gram841 box27686_5_gram842
private theorem box27686_5_gram840_checked : box27686_5_gram840.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram836_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram840_run box27686_5_gram840_left_eq box27686_5_gram840_right_eq box27686_5_gram841_checked box27686_5_gram842_checked

def box27686_5_gram836 : Tree 12 := .split 2 0xa0727031 1 10 (145956960933885) box27686_5_gram837 box27686_5_gram840
private theorem box27686_5_gram836_checked : box27686_5_gram836.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram828_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram836_run box27686_5_gram836_left_eq box27686_5_gram836_right_eq box27686_5_gram837_checked box27686_5_gram840_checked

def box27686_5_gram828 : Tree 12 := .split 2 0x923061a5 3 7 (71905870424373) box27686_5_gram829 box27686_5_gram836
private theorem box27686_5_gram828_checked : box27686_5_gram828.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram818_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram828_run box27686_5_gram828_left_eq box27686_5_gram828_right_eq box27686_5_gram829_checked box27686_5_gram836_checked

def box27686_5_gram818 : Tree 12 := .split 2 0x95415471 1 10 (134169114948800) box27686_5_gram819 box27686_5_gram828
theorem box27686_5_gram818_checked : box27686_5_gram818.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram817_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram818_run box27686_5_gram818_left_eq box27686_5_gram818_right_eq box27686_5_gram819_checked box27686_5_gram828_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
