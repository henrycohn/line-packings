module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box04.Bounds

/-! # Gram checks for row 27658 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_4_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram70_left.bind (run row27658Orientation.signs 4 0x9753954080715071))).map Grid.toRows)
private def box27658_4_gram71_run0 : Option (Grid 12) := box27658_4_gram71_run0Rows.map Grid.ofRows
private theorem box27658_4_gram71_run0_eq : (box27658_4_gram70_left.bind (run row27658Orientation.signs 4 0x9753954080715071)) = box27658_4_gram71_run0 := by decide +kernel

private theorem box27658_4_gram71_run : box27658_4_gram70_left.bind (run row27658Orientation.signs 4 0x9753954080715071) = box27658_4_gram71_run0 :=
  box27658_4_gram71_run0_eq

private def box27658_4_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram71_run0 0 0 0 7 (100036868628963) false).map Grid.toRows)
private def box27658_4_gram71_left : Option (Grid 12) := box27658_4_gram71_leftRows.map Grid.ofRows
private theorem box27658_4_gram71_left_eq : splitChild? row27658Orientation.signs box27658_4_gram71_run0 0 0 0 7 (100036868628963) false = box27658_4_gram71_left := by decide +kernel

private def box27658_4_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram71_run0 0 0 0 7 (100036868628963) true).map Grid.toRows)
private def box27658_4_gram71_right : Option (Grid 12) := box27658_4_gram71_rightRows.map Grid.ofRows
private theorem box27658_4_gram71_right_eq : splitChild? row27658Orientation.signs box27658_4_gram71_run0 0 0 0 7 (100036868628963) true = box27658_4_gram71_right := by decide +kernel

private theorem box27658_4_gram72_run : box27658_4_gram71_left.bind (run row27658Orientation.signs 0 0x0) = box27658_4_gram71_left :=
  run_from_zero row27658Orientation.signs 0 box27658_4_gram71_left

private def box27658_4_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram71_left 0 0 1 7 (-92968713812083) false).map Grid.toRows)
private def box27658_4_gram72_left : Option (Grid 12) := box27658_4_gram72_leftRows.map Grid.ofRows
private theorem box27658_4_gram72_left_eq : splitChild? row27658Orientation.signs box27658_4_gram71_left 0 0 1 7 (-92968713812083) false = box27658_4_gram72_left := by decide +kernel

private def box27658_4_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram71_left 0 0 1 7 (-92968713812083) true).map Grid.toRows)
private def box27658_4_gram72_right : Option (Grid 12) := box27658_4_gram72_rightRows.map Grid.ofRows
private theorem box27658_4_gram72_right_eq : splitChild? row27658Orientation.signs box27658_4_gram71_left 0 0 1 7 (-92968713812083) true = box27658_4_gram72_right := by decide +kernel

private def box27658_4_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram72_left.bind (run row27658Orientation.signs 12 0x40314371425143502130b384547180715071437032707310))).map Grid.toRows)
private def box27658_4_gram73_run0 : Option (Grid 12) := box27658_4_gram73_run0Rows.map Grid.ofRows
private theorem box27658_4_gram73_run0_eq : (box27658_4_gram72_left.bind (run row27658Orientation.signs 12 0x40314371425143502130b384547180715071437032707310)) = box27658_4_gram73_run0 := by decide +kernel

private theorem box27658_4_gram73_run : box27658_4_gram72_left.bind (run row27658Orientation.signs 12 0x40314371425143502130b384547180715071437032707310) = box27658_4_gram73_run0 :=
  box27658_4_gram73_run0_eq

private def box27658_4_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram73_run0 0 0 0 7 (94170302293173) false).map Grid.toRows)
private def box27658_4_gram73_left : Option (Grid 12) := box27658_4_gram73_leftRows.map Grid.ofRows
private theorem box27658_4_gram73_left_eq : splitChild? row27658Orientation.signs box27658_4_gram73_run0 0 0 0 7 (94170302293173) false = box27658_4_gram73_left := by decide +kernel

private def box27658_4_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram73_run0 0 0 0 7 (94170302293173) true).map Grid.toRows)
private def box27658_4_gram73_right : Option (Grid 12) := box27658_4_gram73_rightRows.map Grid.ofRows
private theorem box27658_4_gram73_right_eq : splitChild? row27658Orientation.signs box27658_4_gram73_run0 0 0 0 7 (94170302293173) true = box27658_4_gram73_right := by decide +kernel

private def box27658_4_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram73_left.bind (run row27658Orientation.signs 23 0x65bab673b170b740b540b384b0848470437040515071b290927097402130b0845074b08380737632407132707310))).map Grid.toRows)
private def box27658_4_gram74_run0 : Option (Grid 12) := box27658_4_gram74_run0Rows.map Grid.ofRows
private theorem box27658_4_gram74_run0_eq : (box27658_4_gram73_left.bind (run row27658Orientation.signs 23 0x65bab673b170b740b540b384b0848470437040515071b290927097402130b0845074b08380737632407132707310)) = box27658_4_gram74_run0 := by decide +kernel

private theorem box27658_4_gram74_run : box27658_4_gram73_left.bind (run row27658Orientation.signs 23 0x65bab673b170b740b540b384b0848470437040515071b290927097402130b0845074b08380737632407132707310) = box27658_4_gram74_run0 :=
  box27658_4_gram74_run0_eq

private def box27658_4_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram74_run0 0 0 1 7 (-98330411946667) false).map Grid.toRows)
private def box27658_4_gram74_left : Option (Grid 12) := box27658_4_gram74_leftRows.map Grid.ofRows
private theorem box27658_4_gram74_left_eq : splitChild? row27658Orientation.signs box27658_4_gram74_run0 0 0 1 7 (-98330411946667) false = box27658_4_gram74_left := by decide +kernel

private def box27658_4_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram74_run0 0 0 1 7 (-98330411946667) true).map Grid.toRows)
private def box27658_4_gram74_right : Option (Grid 12) := box27658_4_gram74_rightRows.map Grid.ofRows
private theorem box27658_4_gram74_right_eq : splitChild? row27658Orientation.signs box27658_4_gram74_run0 0 0 1 7 (-98330411946667) true = box27658_4_gram74_right := by decide +kernel

private def box27658_4_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram74_left.bind (run row27658Orientation.signs 21 0xb2a5a265b2846532b28153418270b54065bab084b6738073763284715471437152714271327021707310))).map Grid.toRows)
private def box27658_4_gram75_run0 : Option (Grid 12) := box27658_4_gram75_run0Rows.map Grid.ofRows
private theorem box27658_4_gram75_run0_eq : (box27658_4_gram74_left.bind (run row27658Orientation.signs 21 0xb2a5a265b2846532b28153418270b54065bab084b6738073763284715471437152714271327021707310)) = box27658_4_gram75_run0 := by decide +kernel

private theorem box27658_4_gram75_run : box27658_4_gram74_left.bind (run row27658Orientation.signs 21 0xb2a5a265b2846532b28153418270b54065bab084b6738073763284715471437152714271327021707310) = box27658_4_gram75_run0 :=
  box27658_4_gram75_run0_eq

def box27658_4_gram75 : Tree 12 := .close 21 0xb2a5a265b2846532b28153418270b54065bab084b6738073763284715471437152714271327021707310
private theorem box27658_4_gram75_checked : box27658_4_gram75.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram74_left = true :=
  Tree.checkToFrom_close_eq box27658_4_gram75_run (by decide +kernel)

private def box27658_4_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram74_right.bind (run row27658Orientation.signs 27 0xb182b162b1526152b281b261b6708270b74065ba6097b296b6a5b184b084b67381738073763265326132847152715321327021707310))).map Grid.toRows)
private def box27658_4_gram76_run0 : Option (Grid 12) := box27658_4_gram76_run0Rows.map Grid.ofRows
private theorem box27658_4_gram76_run0_eq : (box27658_4_gram74_right.bind (run row27658Orientation.signs 27 0xb182b162b1526152b281b261b6708270b74065ba6097b296b6a5b184b084b67381738073763265326132847152715321327021707310)) = box27658_4_gram76_run0 := by decide +kernel

private theorem box27658_4_gram76_run : box27658_4_gram74_right.bind (run row27658Orientation.signs 27 0xb182b162b1526152b281b261b6708270b74065ba6097b296b6a5b184b084b67381738073763265326132847152715321327021707310) = box27658_4_gram76_run0 :=
  box27658_4_gram76_run0_eq

def box27658_4_gram76 : Tree 12 := .close 27 0xb182b162b1526152b281b261b6708270b74065ba6097b296b6a5b184b084b67381738073763265326132847152715321327021707310
private theorem box27658_4_gram76_checked : box27658_4_gram76.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram74_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram76_run (by decide +kernel)

def box27658_4_gram74 : Tree 12 := .split 23 0x65bab673b170b740b540b384b0848470437040515071b290927097402130b0845074b08380737632407132707310 1 7 (-98330411946667) box27658_4_gram75 box27658_4_gram76
private theorem box27658_4_gram74_checked : box27658_4_gram74.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram73_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram74_run box27658_4_gram74_left_eq box27658_4_gram74_right_eq box27658_4_gram75_checked box27658_4_gram76_checked

private def box27658_4_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram73_right.bind (run row27658Orientation.signs 12 0x95405073534197402130b384b08343718071407132707310))).map Grid.toRows)
private def box27658_4_gram77_run0 : Option (Grid 12) := box27658_4_gram77_run0Rows.map Grid.ofRows
private theorem box27658_4_gram77_run0_eq : (box27658_4_gram73_right.bind (run row27658Orientation.signs 12 0x95405073534197402130b384b08343718071407132707310)) = box27658_4_gram77_run0 := by decide +kernel

private theorem box27658_4_gram77_run : box27658_4_gram73_right.bind (run row27658Orientation.signs 12 0x95405073534197402130b384b08343718071407132707310) = box27658_4_gram77_run0 :=
  box27658_4_gram77_run0_eq

private def box27658_4_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram77_run0 0 0 1 7 (-98330411946667) false).map Grid.toRows)
private def box27658_4_gram77_left : Option (Grid 12) := box27658_4_gram77_leftRows.map Grid.ofRows
private theorem box27658_4_gram77_left_eq : splitChild? row27658Orientation.signs box27658_4_gram77_run0 0 0 1 7 (-98330411946667) false = box27658_4_gram77_left := by decide +kernel

private def box27658_4_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram77_run0 0 0 1 7 (-98330411946667) true).map Grid.toRows)
private def box27658_4_gram77_right : Option (Grid 12) := box27658_4_gram77_rightRows.map Grid.ofRows
private theorem box27658_4_gram77_right_eq : splitChild? row27658Orientation.signs box27658_4_gram77_run0 0 0 1 7 (-98330411946667) true = box27658_4_gram77_right := by decide +kernel

private def box27658_4_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram77_left.bind (run row27658Orientation.signs 32 0xb1a2b182a152b132b26161b9a296b6a5b2a5a2659174b59365326132b28182715271b29092702170a9509740954065ba2174b5939053a05250715341504142709540b384b184b084b1939173617350739053763284715471437180715071407132707310))).map Grid.toRows)
private def box27658_4_gram78_run0 : Option (Grid 12) := box27658_4_gram78_run0Rows.map Grid.ofRows
private theorem box27658_4_gram78_run0_eq : (box27658_4_gram77_left.bind (run row27658Orientation.signs 32 0xb1a2b182a152b132b26161b9a296b6a5b2a5a2659174b59365326132b28182715271b29092702170a9509740954065ba2174b5939053a05250715341504142709540b384b184b084b1939173617350739053763284715471437180715071407132707310)) = box27658_4_gram78_run0 := by decide +kernel

private def box27658_4_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram78_run0.bind (run row27658Orientation.signs 18 0xb1a2b182a152b132b26161b9a296b6a5b2a5a2659174b59365326132b28182715271b290))).map Grid.toRows)
private def box27658_4_gram78_run32 : Option (Grid 12) := box27658_4_gram78_run32Rows.map Grid.ofRows
private theorem box27658_4_gram78_run32_eq : (box27658_4_gram78_run0.bind (run row27658Orientation.signs 18 0xb1a2b182a152b132b26161b9a296b6a5b2a5a2659174b59365326132b28182715271b290)) = box27658_4_gram78_run32 := by decide +kernel

private theorem box27658_4_gram78_run : box27658_4_gram77_left.bind (run row27658Orientation.signs 50 0xb1a2b182a152b132b26161b9a296b6a5b2a5a2659174b59365326132b28182715271b29092702170a9509740954065ba2174b5939053a05250715341504142709540b384b184b084b1939173617350739053763284715471437180715071407132707310) = box27658_4_gram78_run32 :=
  run_from_eq row27658Orientation.signs 32 18 0xb1a2b182a152b132b26161b9a296b6a5b2a5a2659174b59365326132b28182715271b29092702170a9509740954065ba2174b5939053a05250715341504142709540b384b184b084b1939173617350739053763284715471437180715071407132707310 box27658_4_gram78_run0_eq (box27658_4_gram78_run32_eq)

def box27658_4_gram78 : Tree 12 := .close 50 0xb1a2b182a152b132b26161b9a296b6a5b2a5a2659174b59365326132b28182715271b29092702170a9509740954065ba2174b5939053a05250715341504142709540b384b184b084b1939173617350739053763284715471437180715071407132707310
private theorem box27658_4_gram78_checked : box27658_4_gram78.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram77_left = true :=
  Tree.checkToFrom_close_eq box27658_4_gram78_run (by decide +kernel)

private def box27658_4_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram77_right.bind (run row27658Orientation.signs 32 0x21b8b296b176b6a5b184925365325341b67084708270b740b54095406097b084b1939173817380736073905376326132847154714371527150714071327021707310))).map Grid.toRows)
private def box27658_4_gram79_run0 : Option (Grid 12) := box27658_4_gram79_run0Rows.map Grid.ofRows
private theorem box27658_4_gram79_run0_eq : (box27658_4_gram77_right.bind (run row27658Orientation.signs 32 0x21b8b296b176b6a5b184925365325341b67084708270b740b54095406097b084b1939173817380736073905376326132847154714371527150714071327021707310)) = box27658_4_gram79_run0 := by decide +kernel

private def box27658_4_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram79_run0.bind (run row27658Orientation.signs 1 0x21b8))).map Grid.toRows)
private def box27658_4_gram79_run32 : Option (Grid 12) := box27658_4_gram79_run32Rows.map Grid.ofRows
private theorem box27658_4_gram79_run32_eq : (box27658_4_gram79_run0.bind (run row27658Orientation.signs 1 0x21b8)) = box27658_4_gram79_run32 := by decide +kernel

private theorem box27658_4_gram79_run : box27658_4_gram77_right.bind (run row27658Orientation.signs 33 0x21b8b296b176b6a5b184925365325341b67084708270b740b54095406097b084b1939173817380736073905376326132847154714371527150714071327021707310) = box27658_4_gram79_run32 :=
  run_from_eq row27658Orientation.signs 32 1 0x21b8b296b176b6a5b184925365325341b67084708270b740b54095406097b084b1939173817380736073905376326132847154714371527150714071327021707310 box27658_4_gram79_run0_eq (box27658_4_gram79_run32_eq)

def box27658_4_gram79 : Tree 12 := .close 33 0x21b8b296b176b6a5b184925365325341b67084708270b740b54095406097b084b1939173817380736073905376326132847154714371527150714071327021707310
private theorem box27658_4_gram79_checked : box27658_4_gram79.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram77_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram79_run (by decide +kernel)

def box27658_4_gram77 : Tree 12 := .split 12 0x95405073534197402130b384b08343718071407132707310 1 7 (-98330411946667) box27658_4_gram78 box27658_4_gram79
private theorem box27658_4_gram77_checked : box27658_4_gram77.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram73_right = true :=
  Tree.checkToFrom_split_eq box27658_4_gram77_run box27658_4_gram77_left_eq box27658_4_gram77_right_eq box27658_4_gram78_checked box27658_4_gram79_checked

def box27658_4_gram73 : Tree 12 := .split 12 0x40314371425143502130b384547180715071437032707310 0 7 (94170302293173) box27658_4_gram74 box27658_4_gram77
private theorem box27658_4_gram73_checked : box27658_4_gram73.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram72_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram73_run box27658_4_gram73_left_eq box27658_4_gram73_right_eq box27658_4_gram74_checked box27658_4_gram77_checked

private def box27658_4_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram72_right.bind (run row27658Orientation.signs 25 0x9540b084405161526532b281827152715071b2909270b170217097402130b0845074b0838073425354714371407132707310))).map Grid.toRows)
private def box27658_4_gram80_run0 : Option (Grid 12) := box27658_4_gram80_run0Rows.map Grid.ofRows
private theorem box27658_4_gram80_run0_eq : (box27658_4_gram72_right.bind (run row27658Orientation.signs 25 0x9540b084405161526532b281827152715071b2909270b170217097402130b0845074b0838073425354714371407132707310)) = box27658_4_gram80_run0 := by decide +kernel

private theorem box27658_4_gram80_run : box27658_4_gram72_right.bind (run row27658Orientation.signs 25 0x9540b084405161526532b281827152715071b2909270b170217097402130b0845074b0838073425354714371407132707310) = box27658_4_gram80_run0 :=
  box27658_4_gram80_run0_eq

private def box27658_4_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram80_run0 0 0 0 7 (94170302293173) false).map Grid.toRows)
private def box27658_4_gram80_left : Option (Grid 12) := box27658_4_gram80_leftRows.map Grid.ofRows
private theorem box27658_4_gram80_left_eq : splitChild? row27658Orientation.signs box27658_4_gram80_run0 0 0 0 7 (94170302293173) false = box27658_4_gram80_left := by decide +kernel

private def box27658_4_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram80_run0 0 0 0 7 (94170302293173) true).map Grid.toRows)
private def box27658_4_gram80_right : Option (Grid 12) := box27658_4_gram80_rightRows.map Grid.ofRows
private theorem box27658_4_gram80_right_eq : splitChild? row27658Orientation.signs box27658_4_gram80_run0 0 0 0 7 (94170302293173) true = box27658_4_gram80_right := by decide +kernel

private def box27658_4_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram80_left.bind (run row27658Orientation.signs 32 0x816381b2b1826352b15261528621615065ba86b9b296b284b1849253b6215321987084708270b1709840b54095406097b296b284b084807360739253763265328132613282715271427150714071532142703270217097407310))).map Grid.toRows)
private def box27658_4_gram81_run0 : Option (Grid 12) := box27658_4_gram81_run0Rows.map Grid.ofRows
private theorem box27658_4_gram81_run0_eq : (box27658_4_gram80_left.bind (run row27658Orientation.signs 32 0x816381b2b1826352b15261528621615065ba86b9b296b284b1849253b6215321987084708270b1709840b54095406097b296b284b084807360739253763265328132613282715271427150714071532142703270217097407310)) = box27658_4_gram81_run0 := by decide +kernel

private def box27658_4_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram81_run0.bind (run row27658Orientation.signs 13 0x816381b2b1826352b15261528621615065ba86b9b296b284b184))).map Grid.toRows)
private def box27658_4_gram81_run32 : Option (Grid 12) := box27658_4_gram81_run32Rows.map Grid.ofRows
private theorem box27658_4_gram81_run32_eq : (box27658_4_gram81_run0.bind (run row27658Orientation.signs 13 0x816381b2b1826352b15261528621615065ba86b9b296b284b184)) = box27658_4_gram81_run32 := by decide +kernel

private theorem box27658_4_gram81_run : box27658_4_gram80_left.bind (run row27658Orientation.signs 45 0x816381b2b1826352b15261528621615065ba86b9b296b284b1849253b6215321987084708270b1709840b54095406097b296b284b084807360739253763265328132613282715271427150714071532142703270217097407310) = box27658_4_gram81_run32 :=
  run_from_eq row27658Orientation.signs 32 13 0x816381b2b1826352b15261528621615065ba86b9b296b284b1849253b6215321987084708270b1709840b54095406097b296b284b084807360739253763265328132613282715271427150714071532142703270217097407310 box27658_4_gram81_run0_eq (box27658_4_gram81_run32_eq)

def box27658_4_gram81 : Tree 12 := .close 45 0x816381b2b1826352b15261528621615065ba86b9b296b284b1849253b6215321987084708270b1709840b54095406097b296b284b084807360739253763265328132613282715271427150714071532142703270217097407310
private theorem box27658_4_gram81_checked : box27658_4_gram81.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram80_left = true :=
  Tree.checkToFrom_close_eq box27658_4_gram81_run (by decide +kernel)

private def box27658_4_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram80_right.bind (run row27658Orientation.signs 28 0x1053536265bab6215321b540b296b284b184b084b6738073925376328132613252718071507140715321827042703270b1702170b7407310))).map Grid.toRows)
private def box27658_4_gram82_run0 : Option (Grid 12) := box27658_4_gram82_run0Rows.map Grid.ofRows
private theorem box27658_4_gram82_run0_eq : (box27658_4_gram80_right.bind (run row27658Orientation.signs 28 0x1053536265bab6215321b540b296b284b184b084b6738073925376328132613252718071507140715321827042703270b1702170b7407310)) = box27658_4_gram82_run0 := by decide +kernel

private theorem box27658_4_gram82_run : box27658_4_gram80_right.bind (run row27658Orientation.signs 28 0x1053536265bab6215321b540b296b284b184b084b6738073925376328132613252718071507140715321827042703270b1702170b7407310) = box27658_4_gram82_run0 :=
  box27658_4_gram82_run0_eq

def box27658_4_gram82 : Tree 12 := .close 28 0x1053536265bab6215321b540b296b284b184b084b6738073925376328132613252718071507140715321827042703270b1702170b7407310
private theorem box27658_4_gram82_checked : box27658_4_gram82.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram80_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram82_run (by decide +kernel)

def box27658_4_gram80 : Tree 12 := .split 25 0x9540b084405161526532b281827152715071b2909270b170217097402130b0845074b0838073425354714371407132707310 0 7 (94170302293173) box27658_4_gram81 box27658_4_gram82
private theorem box27658_4_gram80_checked : box27658_4_gram80.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram72_right = true :=
  Tree.checkToFrom_split_eq box27658_4_gram80_run box27658_4_gram80_left_eq box27658_4_gram80_right_eq box27658_4_gram81_checked box27658_4_gram82_checked

def box27658_4_gram72 : Tree 12 := .split 0 0x0 1 7 (-92968713812083) box27658_4_gram73 box27658_4_gram80
private theorem box27658_4_gram72_checked : box27658_4_gram72.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram71_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram72_run box27658_4_gram72_left_eq box27658_4_gram72_right_eq box27658_4_gram73_checked box27658_4_gram80_checked

private def box27658_4_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram71_right.bind (run row27658Orientation.signs 4 0xb384435080715071))).map Grid.toRows)
private def box27658_4_gram83_run0 : Option (Grid 12) := box27658_4_gram83_run0Rows.map Grid.ofRows
private theorem box27658_4_gram83_run0_eq : (box27658_4_gram71_right.bind (run row27658Orientation.signs 4 0xb384435080715071)) = box27658_4_gram83_run0 := by decide +kernel

private theorem box27658_4_gram83_run : box27658_4_gram71_right.bind (run row27658Orientation.signs 4 0xb384435080715071) = box27658_4_gram83_run0 :=
  box27658_4_gram83_run0_eq

private def box27658_4_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram83_run0 0 0 1 7 (-92968713812083) false).map Grid.toRows)
private def box27658_4_gram83_left : Option (Grid 12) := box27658_4_gram83_leftRows.map Grid.ofRows
private theorem box27658_4_gram83_left_eq : splitChild? row27658Orientation.signs box27658_4_gram83_run0 0 0 1 7 (-92968713812083) false = box27658_4_gram83_left := by decide +kernel

private def box27658_4_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram83_run0 0 0 1 7 (-92968713812083) true).map Grid.toRows)
private def box27658_4_gram83_right : Option (Grid 12) := box27658_4_gram83_rightRows.map Grid.ofRows
private theorem box27658_4_gram83_right_eq : splitChild? row27658Orientation.signs box27658_4_gram83_run0 0 0 1 7 (-92968713812083) true = box27658_4_gram83_right := by decide +kernel

private def box27658_4_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram83_left.bind (run row27658Orientation.signs 10 0x954053414031b083547143718071507143707310))).map Grid.toRows)
private def box27658_4_gram84_run0 : Option (Grid 12) := box27658_4_gram84_run0Rows.map Grid.ofRows
private theorem box27658_4_gram84_run0_eq : (box27658_4_gram83_left.bind (run row27658Orientation.signs 10 0x954053414031b083547143718071507143707310)) = box27658_4_gram84_run0 := by decide +kernel

private theorem box27658_4_gram84_run : box27658_4_gram83_left.bind (run row27658Orientation.signs 10 0x954053414031b083547143718071507143707310) = box27658_4_gram84_run0 :=
  box27658_4_gram84_run0_eq

private def box27658_4_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram84_run0 0 0 0 7 (105903434964753) false).map Grid.toRows)
private def box27658_4_gram84_left : Option (Grid 12) := box27658_4_gram84_leftRows.map Grid.ofRows
private theorem box27658_4_gram84_left_eq : splitChild? row27658Orientation.signs box27658_4_gram84_run0 0 0 0 7 (105903434964753) false = box27658_4_gram84_left := by decide +kernel

private def box27658_4_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram84_run0 0 0 0 7 (105903434964753) true).map Grid.toRows)
private def box27658_4_gram84_right : Option (Grid 12) := box27658_4_gram84_rightRows.map Grid.ofRows
private theorem box27658_4_gram84_right_eq : splitChild? row27658Orientation.signs box27658_4_gram84_run0 0 0 0 7 (105903434964753) true = box27658_4_gram84_right := by decide +kernel

private def box27658_4_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram84_left.bind (run row27658Orientation.signs 12 0x65bab5939540905395405073905353414031b38443717310))).map Grid.toRows)
private def box27658_4_gram85_run0 : Option (Grid 12) := box27658_4_gram85_run0Rows.map Grid.ofRows
private theorem box27658_4_gram85_run0_eq : (box27658_4_gram84_left.bind (run row27658Orientation.signs 12 0x65bab5939540905395405073905353414031b38443717310)) = box27658_4_gram85_run0 := by decide +kernel

private theorem box27658_4_gram85_run : box27658_4_gram84_left.bind (run row27658Orientation.signs 12 0x65bab5939540905395405073905353414031b38443717310) = box27658_4_gram85_run0 :=
  box27658_4_gram85_run0_eq

private def box27658_4_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram85_run0 0 0 1 7 (-98330411946667) false).map Grid.toRows)
private def box27658_4_gram85_left : Option (Grid 12) := box27658_4_gram85_leftRows.map Grid.ofRows
private theorem box27658_4_gram85_left_eq : splitChild? row27658Orientation.signs box27658_4_gram85_run0 0 0 1 7 (-98330411946667) false = box27658_4_gram85_left := by decide +kernel

private def box27658_4_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram85_run0 0 0 1 7 (-98330411946667) true).map Grid.toRows)
private def box27658_4_gram85_right : Option (Grid 12) := box27658_4_gram85_rightRows.map Grid.ofRows
private theorem box27658_4_gram85_right_eq : splitChild? row27658Orientation.signs box27658_4_gram85_run0 0 0 1 7 (-98330411946667) true = box27658_4_gram85_right := by decide +kernel

private def box27658_4_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram85_left.bind (run row27658Orientation.signs 32 0xa653a3526352653265baa3b9a9b6a296b376b6a5b695b5935273925365325341b7409540a9b6b6a5b384b084657352735073905376328471547143715071407132707310))).map Grid.toRows)
private def box27658_4_gram86_run0 : Option (Grid 12) := box27658_4_gram86_run0Rows.map Grid.ofRows
private theorem box27658_4_gram86_run0_eq : (box27658_4_gram85_left.bind (run row27658Orientation.signs 32 0xa653a3526352653265baa3b9a9b6a296b376b6a5b695b5935273925365325341b7409540a9b6b6a5b384b084657352735073905376328471547143715071407132707310)) = box27658_4_gram86_run0 := by decide +kernel

private def box27658_4_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram86_run0.bind (run row27658Orientation.signs 2 0xa653a352))).map Grid.toRows)
private def box27658_4_gram86_run32 : Option (Grid 12) := box27658_4_gram86_run32Rows.map Grid.ofRows
private theorem box27658_4_gram86_run32_eq : (box27658_4_gram86_run0.bind (run row27658Orientation.signs 2 0xa653a352)) = box27658_4_gram86_run32 := by decide +kernel

private theorem box27658_4_gram86_run : box27658_4_gram85_left.bind (run row27658Orientation.signs 34 0xa653a3526352653265baa3b9a9b6a296b376b6a5b695b5935273925365325341b7409540a9b6b6a5b384b084657352735073905376328471547143715071407132707310) = box27658_4_gram86_run32 :=
  run_from_eq row27658Orientation.signs 32 2 0xa653a3526352653265baa3b9a9b6a296b376b6a5b695b5935273925365325341b7409540a9b6b6a5b384b084657352735073905376328471547143715071407132707310 box27658_4_gram86_run0_eq (box27658_4_gram86_run32_eq)

def box27658_4_gram86 : Tree 12 := .close 34 0xa653a3526352653265baa3b9a9b6a296b376b6a5b695b5935273925365325341b7409540a9b6b6a5b384b084657352735073905376328471547143715071407132707310
private theorem box27658_4_gram86_checked : box27658_4_gram86.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram85_left = true :=
  Tree.checkToFrom_close_eq box27658_4_gram86_run (by decide +kernel)

private def box27658_4_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram85_right.bind (run row27658Orientation.signs 32 0x926565a3a352a3b9a397a9b6a296b376b6a5b593b76392536532b7409740954065baa9b6b6a5b59352739053653253419540b384b084527376328471547143715071407132707310))).map Grid.toRows)
private def box27658_4_gram87_run0 : Option (Grid 12) := box27658_4_gram87_run0Rows.map Grid.ofRows
private theorem box27658_4_gram87_run0_eq : (box27658_4_gram85_right.bind (run row27658Orientation.signs 32 0x926565a3a352a3b9a397a9b6a296b376b6a5b593b76392536532b7409740954065baa9b6b6a5b59352739053653253419540b384b084527376328471547143715071407132707310)) = box27658_4_gram87_run0 := by decide +kernel

private def box27658_4_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram87_run0.bind (run row27658Orientation.signs 4 0x926565a3a352a3b9))).map Grid.toRows)
private def box27658_4_gram87_run32 : Option (Grid 12) := box27658_4_gram87_run32Rows.map Grid.ofRows
private theorem box27658_4_gram87_run32_eq : (box27658_4_gram87_run0.bind (run row27658Orientation.signs 4 0x926565a3a352a3b9)) = box27658_4_gram87_run32 := by decide +kernel

private theorem box27658_4_gram87_run : box27658_4_gram85_right.bind (run row27658Orientation.signs 36 0x926565a3a352a3b9a397a9b6a296b376b6a5b593b76392536532b7409740954065baa9b6b6a5b59352739053653253419540b384b084527376328471547143715071407132707310) = box27658_4_gram87_run32 :=
  run_from_eq row27658Orientation.signs 32 4 0x926565a3a352a3b9a397a9b6a296b376b6a5b593b76392536532b7409740954065baa9b6b6a5b59352739053653253419540b384b084527376328471547143715071407132707310 box27658_4_gram87_run0_eq (box27658_4_gram87_run32_eq)

def box27658_4_gram87 : Tree 12 := .close 36 0x926565a3a352a3b9a397a9b6a296b376b6a5b593b76392536532b7409740954065baa9b6b6a5b59352739053653253419540b384b084527376328471547143715071407132707310
private theorem box27658_4_gram87_checked : box27658_4_gram87.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram85_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram87_run (by decide +kernel)

def box27658_4_gram85 : Tree 12 := .split 12 0x65bab5939540905395405073905353414031b38443717310 1 7 (-98330411946667) box27658_4_gram86 box27658_4_gram87
private theorem box27658_4_gram85_checked : box27658_4_gram85.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram84_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram85_run box27658_4_gram85_left_eq box27658_4_gram85_right_eq box27658_4_gram86_checked box27658_4_gram87_checked

private def box27658_4_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram84_right.bind (run row27658Orientation.signs 32 0x716565a3a352a3b9a397a9b6a296b376b6a5b593b76392536532b7409740954065baa9b6b6a5b084b5935273905365326132534140319540b384527361732173507390537632437180715071327021707310))).map Grid.toRows)
private def box27658_4_gram88_run0 : Option (Grid 12) := box27658_4_gram88_run0Rows.map Grid.ofRows
private theorem box27658_4_gram88_run0_eq : (box27658_4_gram84_right.bind (run row27658Orientation.signs 32 0x716565a3a352a3b9a397a9b6a296b376b6a5b593b76392536532b7409740954065baa9b6b6a5b084b5935273905365326132534140319540b384527361732173507390537632437180715071327021707310)) = box27658_4_gram88_run0 := by decide +kernel

private def box27658_4_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram88_run0.bind (run row27658Orientation.signs 9 0x716565a3a352a3b9a397a9b6a296b376b6a5))).map Grid.toRows)
private def box27658_4_gram88_run32 : Option (Grid 12) := box27658_4_gram88_run32Rows.map Grid.ofRows
private theorem box27658_4_gram88_run32_eq : (box27658_4_gram88_run0.bind (run row27658Orientation.signs 9 0x716565a3a352a3b9a397a9b6a296b376b6a5)) = box27658_4_gram88_run32 := by decide +kernel

private theorem box27658_4_gram88_run : box27658_4_gram84_right.bind (run row27658Orientation.signs 41 0x716565a3a352a3b9a397a9b6a296b376b6a5b593b76392536532b7409740954065baa9b6b6a5b084b5935273905365326132534140319540b384527361732173507390537632437180715071327021707310) = box27658_4_gram88_run32 :=
  run_from_eq row27658Orientation.signs 32 9 0x716565a3a352a3b9a397a9b6a296b376b6a5b593b76392536532b7409740954065baa9b6b6a5b084b5935273905365326132534140319540b384527361732173507390537632437180715071327021707310 box27658_4_gram88_run0_eq (box27658_4_gram88_run32_eq)

def box27658_4_gram88 : Tree 12 := .close 41 0x716565a3a352a3b9a397a9b6a296b376b6a5b593b76392536532b7409740954065baa9b6b6a5b084b5935273905365326132534140319540b384527361732173507390537632437180715071327021707310
private theorem box27658_4_gram88_checked : box27658_4_gram88.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram84_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram88_run (by decide +kernel)

def box27658_4_gram84 : Tree 12 := .split 10 0x954053414031b083547143718071507143707310 0 7 (105903434964753) box27658_4_gram85 box27658_4_gram88
private theorem box27658_4_gram84_checked : box27658_4_gram84.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram83_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram84_run box27658_4_gram84_left_eq box27658_4_gram84_right_eq box27658_4_gram85_checked box27658_4_gram88_checked

private def box27658_4_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram83_right.bind (run row27658Orientation.signs 2 0x43505471))).map Grid.toRows)
private def box27658_4_gram89_run0 : Option (Grid 12) := box27658_4_gram89_run0Rows.map Grid.ofRows
private theorem box27658_4_gram89_run0_eq : (box27658_4_gram83_right.bind (run row27658Orientation.signs 2 0x43505471)) = box27658_4_gram89_run0 := by decide +kernel

private theorem box27658_4_gram89_run : box27658_4_gram83_right.bind (run row27658Orientation.signs 2 0x43505471) = box27658_4_gram89_run0 :=
  box27658_4_gram89_run0_eq

private def box27658_4_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram89_run0 0 0 0 7 (105903434964753) false).map Grid.toRows)
private def box27658_4_gram89_left : Option (Grid 12) := box27658_4_gram89_leftRows.map Grid.ofRows
private theorem box27658_4_gram89_left_eq : splitChild? row27658Orientation.signs box27658_4_gram89_run0 0 0 0 7 (105903434964753) false = box27658_4_gram89_left := by decide +kernel

private def box27658_4_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram89_run0 0 0 0 7 (105903434964753) true).map Grid.toRows)
private def box27658_4_gram89_right : Option (Grid 12) := box27658_4_gram89_rightRows.map Grid.ofRows
private theorem box27658_4_gram89_right_eq : splitChild? row27658Orientation.signs box27658_4_gram89_run0 0 0 0 7 (105903434964753) true = box27658_4_gram89_right := by decide +kernel

private def box27658_4_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram89_left.bind (run row27658Orientation.signs 32 0x65bab6426497b296b6a59253b642974065ba6497b2969053b6429270974095406497b296b6a5925390539740954065ba905365325321b5409540b284b673b28152715071b290927082704270b1702170b74097402130b384b0845074b0838073425376324371407132707310))).map Grid.toRows)
private def box27658_4_gram90_run0 : Option (Grid 12) := box27658_4_gram90_run0Rows.map Grid.ofRows
private theorem box27658_4_gram90_run0_eq : (box27658_4_gram89_left.bind (run row27658Orientation.signs 32 0x65bab6426497b296b6a59253b642974065ba6497b2969053b6429270974095406497b296b6a5925390539740954065ba905365325321b5409540b284b673b28152715071b290927082704270b1702170b74097402130b384b0845074b0838073425376324371407132707310)) = box27658_4_gram90_run0 := by decide +kernel

private def box27658_4_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram90_run0.bind (run row27658Orientation.signs 22 0x65bab6426497b296b6a59253b642974065ba6497b2969053b6429270974095406497b296b6a5925390539740))).map Grid.toRows)
private def box27658_4_gram90_run32 : Option (Grid 12) := box27658_4_gram90_run32Rows.map Grid.ofRows
private theorem box27658_4_gram90_run32_eq : (box27658_4_gram90_run0.bind (run row27658Orientation.signs 22 0x65bab6426497b296b6a59253b642974065ba6497b2969053b6429270974095406497b296b6a5925390539740)) = box27658_4_gram90_run32 := by decide +kernel

private theorem box27658_4_gram90_run : box27658_4_gram89_left.bind (run row27658Orientation.signs 54 0x65bab6426497b296b6a59253b642974065ba6497b2969053b6429270974095406497b296b6a5925390539740954065ba905365325321b5409540b284b673b28152715071b290927082704270b1702170b74097402130b384b0845074b0838073425376324371407132707310) = box27658_4_gram90_run32 :=
  run_from_eq row27658Orientation.signs 32 22 0x65bab6426497b296b6a59253b642974065ba6497b2969053b6429270974095406497b296b6a5925390539740954065ba905365325321b5409540b284b673b28152715071b290927082704270b1702170b74097402130b384b0845074b0838073425376324371407132707310 box27658_4_gram90_run0_eq (box27658_4_gram90_run32_eq)

private def box27658_4_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram90_run32 0 0 1 7 (-87607015677499) false).map Grid.toRows)
private def box27658_4_gram90_left : Option (Grid 12) := box27658_4_gram90_leftRows.map Grid.ofRows
private theorem box27658_4_gram90_left_eq : splitChild? row27658Orientation.signs box27658_4_gram90_run32 0 0 1 7 (-87607015677499) false = box27658_4_gram90_left := by decide +kernel

private def box27658_4_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram90_run32 0 0 1 7 (-87607015677499) true).map Grid.toRows)
private def box27658_4_gram90_right : Option (Grid 12) := box27658_4_gram90_rightRows.map Grid.ofRows
private theorem box27658_4_gram90_right_eq : splitChild? row27658Orientation.signs box27658_4_gram90_run32 0 0 1 7 (-87607015677499) true = box27658_4_gram90_right := by decide +kernel

private def box27658_4_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram90_left.bind (run row27658Orientation.signs 26 0xb182b16261526132827065bab6a5b2a5a265b284b184b67381738073615276326532847182715271807153213270b17021707310))).map Grid.toRows)
private def box27658_4_gram91_run0 : Option (Grid 12) := box27658_4_gram91_run0Rows.map Grid.ofRows
private theorem box27658_4_gram91_run0_eq : (box27658_4_gram90_left.bind (run row27658Orientation.signs 26 0xb182b16261526132827065bab6a5b2a5a265b284b184b67381738073615276326532847182715271807153213270b17021707310)) = box27658_4_gram91_run0 := by decide +kernel

private theorem box27658_4_gram91_run : box27658_4_gram90_left.bind (run row27658Orientation.signs 26 0xb182b16261526132827065bab6a5b2a5a265b284b184b67381738073615276326532847182715271807153213270b17021707310) = box27658_4_gram91_run0 :=
  box27658_4_gram91_run0_eq

def box27658_4_gram91 : Tree 12 := .close 26 0xb182b16261526132827065bab6a5b2a5a265b284b184b67381738073615276326532847182715271807153213270b17021707310
private theorem box27658_4_gram91_checked : box27658_4_gram91.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram90_left = true :=
  Tree.checkToFrom_close_eq box27658_4_gram91_run (by decide +kernel)

private def box27658_4_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram90_right.bind (run row27658Orientation.signs 26 0xb062b052b281b261827081306097b296b6a5b184b084807360736152763265328132613284718271527150715321327021707310))).map Grid.toRows)
private def box27658_4_gram92_run0 : Option (Grid 12) := box27658_4_gram92_run0Rows.map Grid.ofRows
private theorem box27658_4_gram92_run0_eq : (box27658_4_gram90_right.bind (run row27658Orientation.signs 26 0xb062b052b281b261827081306097b296b6a5b184b084807360736152763265328132613284718271527150715321327021707310)) = box27658_4_gram92_run0 := by decide +kernel

private theorem box27658_4_gram92_run : box27658_4_gram90_right.bind (run row27658Orientation.signs 26 0xb062b052b281b261827081306097b296b6a5b184b084807360736152763265328132613284718271527150715321327021707310) = box27658_4_gram92_run0 :=
  box27658_4_gram92_run0_eq

def box27658_4_gram92 : Tree 12 := .close 26 0xb062b052b281b261827081306097b296b6a5b184b084807360736152763265328132613284718271527150715321327021707310
private theorem box27658_4_gram92_checked : box27658_4_gram92.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram90_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram92_run (by decide +kernel)

def box27658_4_gram90 : Tree 12 := .split 54 0x65bab6426497b296b6a59253b642974065ba6497b2969053b6429270974095406497b296b6a5925390539740954065ba905365325321b5409540b284b673b28152715071b290927082704270b1702170b74097402130b384b0845074b0838073425376324371407132707310 1 7 (-87607015677499) box27658_4_gram91 box27658_4_gram92
private theorem box27658_4_gram90_checked : box27658_4_gram90.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram89_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram90_run box27658_4_gram90_left_eq box27658_4_gram90_right_eq box27658_4_gram91_checked box27658_4_gram92_checked

private def box27658_4_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram89_right.bind (run row27658Orientation.signs 20 0x974021749053427095409140407153414031b384b083425360726152653243718071507132707310))).map Grid.toRows)
private def box27658_4_gram93_run0 : Option (Grid 12) := box27658_4_gram93_run0Rows.map Grid.ofRows
private theorem box27658_4_gram93_run0_eq : (box27658_4_gram89_right.bind (run row27658Orientation.signs 20 0x974021749053427095409140407153414031b384b083425360726152653243718071507132707310)) = box27658_4_gram93_run0 := by decide +kernel

private theorem box27658_4_gram93_run : box27658_4_gram89_right.bind (run row27658Orientation.signs 20 0x974021749053427095409140407153414031b384b083425360726152653243718071507132707310) = box27658_4_gram93_run0 :=
  box27658_4_gram93_run0_eq

private def box27658_4_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram93_run0 0 0 1 7 (-87607015677499) false).map Grid.toRows)
private def box27658_4_gram93_left : Option (Grid 12) := box27658_4_gram93_leftRows.map Grid.ofRows
private theorem box27658_4_gram93_left_eq : splitChild? row27658Orientation.signs box27658_4_gram93_run0 0 0 1 7 (-87607015677499) false = box27658_4_gram93_left := by decide +kernel

private def box27658_4_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram93_run0 0 0 1 7 (-87607015677499) true).map Grid.toRows)
private def box27658_4_gram93_right : Option (Grid 12) := box27658_4_gram93_rightRows.map Grid.ofRows
private theorem box27658_4_gram93_right_eq : splitChild? row27658Orientation.signs box27658_4_gram93_run0 0 0 1 7 (-87607015677499) true = box27658_4_gram93_right := by decide +kernel

private def box27658_4_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram93_left.bind (run row27658Orientation.signs 32 0xb5a2b532b281b261b187b2a6a296b176b6a5b76365ba61b9a9b6b6a5b6959174b593653261328271b29092709740954065ba2174b59352739053534150414270b7409540b384b184b0845074b193917361739053763284715471437180715071407132707310))).map Grid.toRows)
private def box27658_4_gram94_run0 : Option (Grid 12) := box27658_4_gram94_run0Rows.map Grid.ofRows
private theorem box27658_4_gram94_run0_eq : (box27658_4_gram93_left.bind (run row27658Orientation.signs 32 0xb5a2b532b281b261b187b2a6a296b176b6a5b76365ba61b9a9b6b6a5b6959174b593653261328271b29092709740954065ba2174b59352739053534150414270b7409540b384b184b0845074b193917361739053763284715471437180715071407132707310)) = box27658_4_gram94_run0 := by decide +kernel

private def box27658_4_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram94_run0.bind (run row27658Orientation.signs 19 0xb5a2b532b281b261b187b2a6a296b176b6a5b76365ba61b9a9b6b6a5b6959174b59365326132))).map Grid.toRows)
private def box27658_4_gram94_run32 : Option (Grid 12) := box27658_4_gram94_run32Rows.map Grid.ofRows
private theorem box27658_4_gram94_run32_eq : (box27658_4_gram94_run0.bind (run row27658Orientation.signs 19 0xb5a2b532b281b261b187b2a6a296b176b6a5b76365ba61b9a9b6b6a5b6959174b59365326132)) = box27658_4_gram94_run32 := by decide +kernel

private theorem box27658_4_gram94_run : box27658_4_gram93_left.bind (run row27658Orientation.signs 51 0xb5a2b532b281b261b187b2a6a296b176b6a5b76365ba61b9a9b6b6a5b6959174b593653261328271b29092709740954065ba2174b59352739053534150414270b7409540b384b184b0845074b193917361739053763284715471437180715071407132707310) = box27658_4_gram94_run32 :=
  run_from_eq row27658Orientation.signs 32 19 0xb5a2b532b281b261b187b2a6a296b176b6a5b76365ba61b9a9b6b6a5b6959174b593653261328271b29092709740954065ba2174b59352739053534150414270b7409540b384b184b0845074b193917361739053763284715471437180715071407132707310 box27658_4_gram94_run0_eq (box27658_4_gram94_run32_eq)

def box27658_4_gram94 : Tree 12 := .close 51 0xb5a2b532b281b261b187b2a6a296b176b6a5b76365ba61b9a9b6b6a5b6959174b593653261328271b29092709740954065ba2174b59352739053534150414270b7409540b384b184b0845074b193917361739053763284715471437180715071407132707310
private theorem box27658_4_gram94_checked : box27658_4_gram94.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram93_left = true :=
  Tree.checkToFrom_close_eq box27658_4_gram94_run (by decide +kernel)

private def box27658_4_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram93_right.bind (run row27658Orientation.signs 30 0x21b8b296b176b6a5b184925365325341b6708270b170b740b54095408130b08450746573807360737632613284715471437152714071327021707310))).map Grid.toRows)
private def box27658_4_gram95_run0 : Option (Grid 12) := box27658_4_gram95_run0Rows.map Grid.ofRows
private theorem box27658_4_gram95_run0_eq : (box27658_4_gram93_right.bind (run row27658Orientation.signs 30 0x21b8b296b176b6a5b184925365325341b6708270b170b740b54095408130b08450746573807360737632613284715471437152714071327021707310)) = box27658_4_gram95_run0 := by decide +kernel

private theorem box27658_4_gram95_run : box27658_4_gram93_right.bind (run row27658Orientation.signs 30 0x21b8b296b176b6a5b184925365325341b6708270b170b740b54095408130b08450746573807360737632613284715471437152714071327021707310) = box27658_4_gram95_run0 :=
  box27658_4_gram95_run0_eq

def box27658_4_gram95 : Tree 12 := .close 30 0x21b8b296b176b6a5b184925365325341b6708270b170b740b54095408130b08450746573807360737632613284715471437152714071327021707310
private theorem box27658_4_gram95_checked : box27658_4_gram95.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram93_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram95_run (by decide +kernel)

def box27658_4_gram93 : Tree 12 := .split 20 0x974021749053427095409140407153414031b384b083425360726152653243718071507132707310 1 7 (-87607015677499) box27658_4_gram94 box27658_4_gram95
private theorem box27658_4_gram93_checked : box27658_4_gram93.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram89_right = true :=
  Tree.checkToFrom_split_eq box27658_4_gram93_run box27658_4_gram93_left_eq box27658_4_gram93_right_eq box27658_4_gram94_checked box27658_4_gram95_checked

def box27658_4_gram89 : Tree 12 := .split 2 0x43505471 0 7 (105903434964753) box27658_4_gram90 box27658_4_gram93
private theorem box27658_4_gram89_checked : box27658_4_gram89.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram83_right = true :=
  Tree.checkToFrom_split_eq box27658_4_gram89_run box27658_4_gram89_left_eq box27658_4_gram89_right_eq box27658_4_gram90_checked box27658_4_gram93_checked

def box27658_4_gram83 : Tree 12 := .split 4 0xb384435080715071 1 7 (-92968713812083) box27658_4_gram84 box27658_4_gram89
private theorem box27658_4_gram83_checked : box27658_4_gram83.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram71_right = true :=
  Tree.checkToFrom_split_eq box27658_4_gram83_run box27658_4_gram83_left_eq box27658_4_gram83_right_eq box27658_4_gram84_checked box27658_4_gram89_checked

def box27658_4_gram71 : Tree 12 := .split 4 0x9753954080715071 0 7 (100036868628963) box27658_4_gram72 box27658_4_gram83
theorem box27658_4_gram71_checked : box27658_4_gram71.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram70_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram71_run box27658_4_gram71_left_eq box27658_4_gram71_right_eq box27658_4_gram72_checked box27658_4_gram83_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
