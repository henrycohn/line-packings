module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8291 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8291_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8291Pattern row8291Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box8291_7_start : Option (Grid 12) := box8291_7_startRows.map Grid.ofRows
private theorem box8291_7_start_eq : (some (angleStart row8291Pattern row8291Cuts (206373934487043, 206743370393976))) = box8291_7_start := by decide +kernel

private def box8291_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_7_start.bind (run row8291Orientation.signs 15 0x70314021214032107143437187a9b4a892a682a6a28651a4a8648341a041))).map Grid.toRows)
private def box8291_7_gram0_run0 : Option (Grid 12) := box8291_7_gram0_run0Rows.map Grid.ofRows
private theorem box8291_7_gram0_run0_eq : (box8291_7_start.bind (run row8291Orientation.signs 15 0x70314021214032107143437187a9b4a892a682a6a28651a4a8648341a041)) = box8291_7_gram0_run0 := by decide +kernel

private theorem box8291_7_gram0_run : box8291_7_start.bind (run row8291Orientation.signs 15 0x70314021214032107143437187a9b4a892a682a6a28651a4a8648341a041) = box8291_7_gram0_run0 :=
  box8291_7_gram0_run0_eq

private def box8291_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_7_gram0_run0 0 0 0 6 (113944985933378) false).map Grid.toRows)
private def box8291_7_gram0_left : Option (Grid 12) := box8291_7_gram0_leftRows.map Grid.ofRows
private theorem box8291_7_gram0_left_eq : splitChild? row8291Orientation.signs box8291_7_gram0_run0 0 0 0 6 (113944985933378) false = box8291_7_gram0_left := by decide +kernel

private def box8291_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_7_gram0_run0 0 0 0 6 (113944985933378) true).map Grid.toRows)
private def box8291_7_gram0_right : Option (Grid 12) := box8291_7_gram0_rightRows.map Grid.ofRows
private theorem box8291_7_gram0_right_eq : splitChild? row8291Orientation.signs box8291_7_gram0_run0 0 0 0 6 (113944985933378) true = box8291_7_gram0_right := by decide +kernel

private theorem box8291_7_gram1_run : box8291_7_gram0_left.bind (run row8291Orientation.signs 0 0x0) = box8291_7_gram0_left :=
  run_from_zero row8291Orientation.signs 0 box8291_7_gram0_left

private def box8291_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_7_gram0_left 0 0 0 4 (79629503082678) false).map Grid.toRows)
private def box8291_7_gram1_left : Option (Grid 12) := box8291_7_gram1_leftRows.map Grid.ofRows
private theorem box8291_7_gram1_left_eq : splitChild? row8291Orientation.signs box8291_7_gram0_left 0 0 0 4 (79629503082678) false = box8291_7_gram1_left := by decide +kernel

private def box8291_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_7_gram0_left 0 0 0 4 (79629503082678) true).map Grid.toRows)
private def box8291_7_gram1_right : Option (Grid 12) := box8291_7_gram1_rightRows.map Grid.ofRows
private theorem box8291_7_gram1_right_eq : splitChild? row8291Orientation.signs box8291_7_gram0_left 0 0 0 4 (79629503082678) true = box8291_7_gram1_right := by decide +kernel

private def box8291_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_7_gram1_left.bind (run row8291Orientation.signs 2 0x90418041))).map Grid.toRows)
private def box8291_7_gram2_run0 : Option (Grid 12) := box8291_7_gram2_run0Rows.map Grid.ofRows
private theorem box8291_7_gram2_run0_eq : (box8291_7_gram1_left.bind (run row8291Orientation.signs 2 0x90418041)) = box8291_7_gram2_run0 := by decide +kernel

private theorem box8291_7_gram2_run : box8291_7_gram1_left.bind (run row8291Orientation.signs 2 0x90418041) = box8291_7_gram2_run0 :=
  box8291_7_gram2_run0_eq

private def box8291_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_7_gram2_run0 0 0 0 6 (67545793703079) false).map Grid.toRows)
private def box8291_7_gram2_left : Option (Grid 12) := box8291_7_gram2_leftRows.map Grid.ofRows
private theorem box8291_7_gram2_left_eq : splitChild? row8291Orientation.signs box8291_7_gram2_run0 0 0 0 6 (67545793703079) false = box8291_7_gram2_left := by decide +kernel

private def box8291_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_7_gram2_run0 0 0 0 6 (67545793703079) true).map Grid.toRows)
private def box8291_7_gram2_right : Option (Grid 12) := box8291_7_gram2_rightRows.map Grid.ofRows
private theorem box8291_7_gram2_right_eq : splitChild? row8291Orientation.signs box8291_7_gram2_run0 0 0 0 6 (67545793703079) true = box8291_7_gram2_right := by decide +kernel

private def box8291_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_7_gram2_left.bind (run row8291Orientation.signs 4 0xa610a096a0869064))).map Grid.toRows)
private def box8291_7_gram3_run0 : Option (Grid 12) := box8291_7_gram3_run0Rows.map Grid.ofRows
private theorem box8291_7_gram3_run0_eq : (box8291_7_gram2_left.bind (run row8291Orientation.signs 4 0xa610a096a0869064)) = box8291_7_gram3_run0 := by decide +kernel

private theorem box8291_7_gram3_run : box8291_7_gram2_left.bind (run row8291Orientation.signs 4 0xa610a096a0869064) = box8291_7_gram3_run0 :=
  box8291_7_gram3_run0_eq

def box8291_7_gram3 : Tree 12 := .close 4 0xa610a096a0869064
private theorem box8291_7_gram3_checked : box8291_7_gram3.checkToFrom row8291Orientation.signs (fun _ => false) box8291_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box8291_7_gram3_run (by decide +kernel)

private def box8291_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_7_gram2_right.bind (run row8291Orientation.signs 1 0x8062))).map Grid.toRows)
private def box8291_7_gram4_run0 : Option (Grid 12) := box8291_7_gram4_run0Rows.map Grid.ofRows
private theorem box8291_7_gram4_run0_eq : (box8291_7_gram2_right.bind (run row8291Orientation.signs 1 0x8062)) = box8291_7_gram4_run0 := by decide +kernel

private theorem box8291_7_gram4_run : box8291_7_gram2_right.bind (run row8291Orientation.signs 1 0x8062) = box8291_7_gram4_run0 :=
  box8291_7_gram4_run0_eq

private def box8291_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_7_gram4_run0 0 0 0 4 (50388052277729) false).map Grid.toRows)
private def box8291_7_gram4_left : Option (Grid 12) := box8291_7_gram4_leftRows.map Grid.ofRows
private theorem box8291_7_gram4_left_eq : splitChild? row8291Orientation.signs box8291_7_gram4_run0 0 0 0 4 (50388052277729) false = box8291_7_gram4_left := by decide +kernel

private def box8291_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_7_gram4_run0 0 0 0 4 (50388052277729) true).map Grid.toRows)
private def box8291_7_gram4_right : Option (Grid 12) := box8291_7_gram4_rightRows.map Grid.ofRows
private theorem box8291_7_gram4_right_eq : splitChild? row8291Orientation.signs box8291_7_gram4_run0 0 0 0 4 (50388052277729) true = box8291_7_gram4_right := by decide +kernel

private def box8291_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_7_gram4_left.bind (run row8291Orientation.signs 27 0x761076a960a87064718370838031a7408130831087a976a970a8769883a680a6a064a361a740a3206320a08460848064804132404310))).map Grid.toRows)
private def box8291_7_gram5_run0 : Option (Grid 12) := box8291_7_gram5_run0Rows.map Grid.ofRows
private theorem box8291_7_gram5_run0_eq : (box8291_7_gram4_left.bind (run row8291Orientation.signs 27 0x761076a960a87064718370838031a7408130831087a976a970a8769883a680a6a064a361a740a3206320a08460848064804132404310)) = box8291_7_gram5_run0 := by decide +kernel

private theorem box8291_7_gram5_run : box8291_7_gram4_left.bind (run row8291Orientation.signs 27 0x761076a960a87064718370838031a7408130831087a976a970a8769883a680a6a064a361a740a3206320a08460848064804132404310) = box8291_7_gram5_run0 :=
  box8291_7_gram5_run0_eq

def box8291_7_gram5 : Tree 12 := .close 27 0x761076a960a87064718370838031a7408130831087a976a970a8769883a680a6a064a361a740a3206320a08460848064804132404310
private theorem box8291_7_gram5_checked : box8291_7_gram5.checkToFrom row8291Orientation.signs (fun _ => false) box8291_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box8291_7_gram5_run (by decide +kernel)

private def box8291_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_7_gram4_right.bind (run row8291Orientation.signs 20 0x1096908691a49084a164806461306320631060a8a098809690649042926163418041324021404310))).map Grid.toRows)
private def box8291_7_gram6_run0 : Option (Grid 12) := box8291_7_gram6_run0Rows.map Grid.ofRows
private theorem box8291_7_gram6_run0_eq : (box8291_7_gram4_right.bind (run row8291Orientation.signs 20 0x1096908691a49084a164806461306320631060a8a098809690649042926163418041324021404310)) = box8291_7_gram6_run0 := by decide +kernel

private theorem box8291_7_gram6_run : box8291_7_gram4_right.bind (run row8291Orientation.signs 20 0x1096908691a49084a164806461306320631060a8a098809690649042926163418041324021404310) = box8291_7_gram6_run0 :=
  box8291_7_gram6_run0_eq

def box8291_7_gram6 : Tree 12 := .close 20 0x1096908691a49084a164806461306320631060a8a098809690649042926163418041324021404310
private theorem box8291_7_gram6_checked : box8291_7_gram6.checkToFrom row8291Orientation.signs (fun _ => false) box8291_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box8291_7_gram6_run (by decide +kernel)

def box8291_7_gram4 : Tree 12 := .split 1 0x8062 0 4 (50388052277729) box8291_7_gram5 box8291_7_gram6
private theorem box8291_7_gram4_checked : box8291_7_gram4.checkToFrom row8291Orientation.signs (fun _ => false) box8291_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box8291_7_gram4_run box8291_7_gram4_left_eq box8291_7_gram4_right_eq box8291_7_gram5_checked box8291_7_gram6_checked

def box8291_7_gram2 : Tree 12 := .split 2 0x90418041 0 6 (67545793703079) box8291_7_gram3 box8291_7_gram4
private theorem box8291_7_gram2_checked : box8291_7_gram2.checkToFrom row8291Orientation.signs (fun _ => false) box8291_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box8291_7_gram2_run box8291_7_gram2_left_eq box8291_7_gram2_right_eq box8291_7_gram3_checked box8291_7_gram4_checked

private def box8291_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_7_gram1_right.bind (run row8291Orientation.signs 32 0x9052904292619251403151902140431095a885b742a595a4507454a250a27542914251429261a0418790754021408096a286908642a582947243704354a2914290429261804140317290324021404310a286908642a5829450a29261804140312140431060a8a28690a48294908470439261403121404310804140314310))).map Grid.toRows)
private def box8291_7_gram7_run0 : Option (Grid 12) := box8291_7_gram7_run0Rows.map Grid.ofRows
private theorem box8291_7_gram7_run0_eq : (box8291_7_gram1_right.bind (run row8291Orientation.signs 32 0x9052904292619251403151902140431095a885b742a595a4507454a250a27542914251429261a0418790754021408096a286908642a582947243704354a2914290429261804140317290324021404310a286908642a5829450a29261804140312140431060a8a28690a48294908470439261403121404310804140314310)) = box8291_7_gram7_run0 := by decide +kernel

private def box8291_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_7_gram7_run0.bind (run row8291Orientation.signs 31 0x9052904292619251403151902140431095a885b742a595a4507454a250a27542914251429261a0418790754021408096a286908642a582947243704354a2))).map Grid.toRows)
private def box8291_7_gram7_run32 : Option (Grid 12) := box8291_7_gram7_run32Rows.map Grid.ofRows
private theorem box8291_7_gram7_run32_eq : (box8291_7_gram7_run0.bind (run row8291Orientation.signs 31 0x9052904292619251403151902140431095a885b742a595a4507454a250a27542914251429261a0418790754021408096a286908642a582947243704354a2)) = box8291_7_gram7_run32 := by decide +kernel

private theorem box8291_7_gram7_run : box8291_7_gram1_right.bind (run row8291Orientation.signs 63 0x9052904292619251403151902140431095a885b742a595a4507454a250a27542914251429261a0418790754021408096a286908642a582947243704354a2914290429261804140317290324021404310a286908642a5829450a29261804140312140431060a8a28690a48294908470439261403121404310804140314310) = box8291_7_gram7_run32 :=
  run_from_eq row8291Orientation.signs 32 31 0x9052904292619251403151902140431095a885b742a595a4507454a250a27542914251429261a0418790754021408096a286908642a582947243704354a2914290429261804140317290324021404310a286908642a5829450a29261804140312140431060a8a28690a48294908470439261403121404310804140314310 box8291_7_gram7_run0_eq (box8291_7_gram7_run32_eq)

def box8291_7_gram7 : Tree 12 := .close 63 0x9052904292619251403151902140431095a885b742a595a4507454a250a27542914251429261a0418790754021408096a286908642a582947243704354a2914290429261804140317290324021404310a286908642a5829450a29261804140312140431060a8a28690a48294908470439261403121404310804140314310
private theorem box8291_7_gram7_checked : box8291_7_gram7.checkToFrom row8291Orientation.signs (fun _ => false) box8291_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box8291_7_gram7_run (by decide +kernel)

def box8291_7_gram1 : Tree 12 := .split 0 0x0 0 4 (79629503082678) box8291_7_gram2 box8291_7_gram7
private theorem box8291_7_gram1_checked : box8291_7_gram1.checkToFrom row8291Orientation.signs (fun _ => false) box8291_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box8291_7_gram1_run box8291_7_gram1_left_eq box8291_7_gram1_right_eq box8291_7_gram2_checked box8291_7_gram7_checked

private def box8291_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_7_gram0_right.bind (run row8291Orientation.signs 1 0x4061))).map Grid.toRows)
private def box8291_7_gram8_run0 : Option (Grid 12) := box8291_7_gram8_run0Rows.map Grid.ofRows
private theorem box8291_7_gram8_run0_eq : (box8291_7_gram0_right.bind (run row8291Orientation.signs 1 0x4061)) = box8291_7_gram8_run0 := by decide +kernel

private theorem box8291_7_gram8_run : box8291_7_gram0_right.bind (run row8291Orientation.signs 1 0x4061) = box8291_7_gram8_run0 :=
  box8291_7_gram8_run0_eq

private def box8291_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_7_gram8_run0 0 0 0 4 (76346444226914) false).map Grid.toRows)
private def box8291_7_gram8_left : Option (Grid 12) := box8291_7_gram8_leftRows.map Grid.ofRows
private theorem box8291_7_gram8_left_eq : splitChild? row8291Orientation.signs box8291_7_gram8_run0 0 0 0 4 (76346444226914) false = box8291_7_gram8_left := by decide +kernel

private def box8291_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_7_gram8_run0 0 0 0 4 (76346444226914) true).map Grid.toRows)
private def box8291_7_gram8_right : Option (Grid 12) := box8291_7_gram8_rightRows.map Grid.ofRows
private theorem box8291_7_gram8_right_eq : splitChild? row8291Orientation.signs box8291_7_gram8_run0 0 0 0 4 (76346444226914) true = box8291_7_gram8_right := by decide +kernel

private theorem box8291_7_gram9_run : box8291_7_gram8_left.bind (run row8291Orientation.signs 0 0x0) = box8291_7_gram8_left :=
  run_from_zero row8291Orientation.signs 0 box8291_7_gram8_left

private def box8291_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_7_gram8_left 0 0 0 6 (160344178163677) false).map Grid.toRows)
private def box8291_7_gram9_left : Option (Grid 12) := box8291_7_gram9_leftRows.map Grid.ofRows
private theorem box8291_7_gram9_left_eq : splitChild? row8291Orientation.signs box8291_7_gram8_left 0 0 0 6 (160344178163677) false = box8291_7_gram9_left := by decide +kernel

private def box8291_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_7_gram8_left 0 0 0 6 (160344178163677) true).map Grid.toRows)
private def box8291_7_gram9_right : Option (Grid 12) := box8291_7_gram9_rightRows.map Grid.ofRows
private theorem box8291_7_gram9_right_eq : splitChild? row8291Orientation.signs box8291_7_gram8_left 0 0 0 6 (160344178163677) true = box8291_7_gram9_right := by decide +kernel

private def box8291_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_7_gram9_left.bind (run row8291Orientation.signs 1 0x9062))).map Grid.toRows)
private def box8291_7_gram10_run0 : Option (Grid 12) := box8291_7_gram10_run0Rows.map Grid.ofRows
private theorem box8291_7_gram10_run0_eq : (box8291_7_gram9_left.bind (run row8291Orientation.signs 1 0x9062)) = box8291_7_gram10_run0 := by decide +kernel

private theorem box8291_7_gram10_run : box8291_7_gram9_left.bind (run row8291Orientation.signs 1 0x9062) = box8291_7_gram10_run0 :=
  box8291_7_gram10_run0_eq

private def box8291_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_7_gram10_run0 0 0 0 4 (48746522849847) false).map Grid.toRows)
private def box8291_7_gram10_left : Option (Grid 12) := box8291_7_gram10_leftRows.map Grid.ofRows
private theorem box8291_7_gram10_left_eq : splitChild? row8291Orientation.signs box8291_7_gram10_run0 0 0 0 4 (48746522849847) false = box8291_7_gram10_left := by decide +kernel

private def box8291_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_7_gram10_run0 0 0 0 4 (48746522849847) true).map Grid.toRows)
private def box8291_7_gram10_right : Option (Grid 12) := box8291_7_gram10_rightRows.map Grid.ofRows
private theorem box8291_7_gram10_right_eq : splitChild? row8291Orientation.signs box8291_7_gram10_run0 0 0 0 4 (48746522849847) true = box8291_7_gram10_right := by decide +kernel

private def box8291_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_7_gram10_left.bind (run row8291Orientation.signs 4 0x213090a432404310))).map Grid.toRows)
private def box8291_7_gram11_run0 : Option (Grid 12) := box8291_7_gram11_run0Rows.map Grid.ofRows
private theorem box8291_7_gram11_run0_eq : (box8291_7_gram10_left.bind (run row8291Orientation.signs 4 0x213090a432404310)) = box8291_7_gram11_run0 := by decide +kernel

private theorem box8291_7_gram11_run : box8291_7_gram10_left.bind (run row8291Orientation.signs 4 0x213090a432404310) = box8291_7_gram11_run0 :=
  box8291_7_gram11_run0_eq

private def box8291_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_7_gram11_run0 0 0 0 6 (137144582048527) false).map Grid.toRows)
private def box8291_7_gram11_left : Option (Grid 12) := box8291_7_gram11_leftRows.map Grid.ofRows
private theorem box8291_7_gram11_left_eq : splitChild? row8291Orientation.signs box8291_7_gram11_run0 0 0 0 6 (137144582048527) false = box8291_7_gram11_left := by decide +kernel

private def box8291_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_7_gram11_run0 0 0 0 6 (137144582048527) true).map Grid.toRows)
private def box8291_7_gram11_right : Option (Grid 12) := box8291_7_gram11_rightRows.map Grid.ofRows
private theorem box8291_7_gram11_right_eq : splitChild? row8291Orientation.signs box8291_7_gram11_run0 0 0 0 6 (137144582048527) true = box8291_7_gram11_right := by decide +kernel

private def box8291_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_7_gram11_left.bind (run row8291Orientation.signs 15 0x50a276a976987096a2869084a740874080a68296a06492619260a0949064))).map Grid.toRows)
private def box8291_7_gram12_run0 : Option (Grid 12) := box8291_7_gram12_run0Rows.map Grid.ofRows
private theorem box8291_7_gram12_run0_eq : (box8291_7_gram11_left.bind (run row8291Orientation.signs 15 0x50a276a976987096a2869084a740874080a68296a06492619260a0949064)) = box8291_7_gram12_run0 := by decide +kernel

private theorem box8291_7_gram12_run : box8291_7_gram11_left.bind (run row8291Orientation.signs 15 0x50a276a976987096a2869084a740874080a68296a06492619260a0949064) = box8291_7_gram12_run0 :=
  box8291_7_gram12_run0_eq

private def box8291_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_7_gram12_run0 0 0 0 4 (34946562161313) false).map Grid.toRows)
private def box8291_7_gram12_left : Option (Grid 12) := box8291_7_gram12_leftRows.map Grid.ofRows
private theorem box8291_7_gram12_left_eq : splitChild? row8291Orientation.signs box8291_7_gram12_run0 0 0 0 4 (34946562161313) false = box8291_7_gram12_left := by decide +kernel

private def box8291_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_7_gram12_run0 0 0 0 4 (34946562161313) true).map Grid.toRows)
private def box8291_7_gram12_right : Option (Grid 12) := box8291_7_gram12_rightRows.map Grid.ofRows
private theorem box8291_7_gram12_right_eq : splitChild? row8291Orientation.signs box8291_7_gram12_run0 0 0 0 4 (34946562161313) true = box8291_7_gram12_right := by decide +kernel

private def box8291_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_7_gram12_left.bind (run row8291Orientation.signs 29 0x82b7b287829672b5b2a58764b2739261ba8076407540b34082407240324072302130b09880a690a4a0647064b0737043b34254a0426032404310))).map Grid.toRows)
private def box8291_7_gram13_run0 : Option (Grid 12) := box8291_7_gram13_run0Rows.map Grid.ofRows
private theorem box8291_7_gram13_run0_eq : (box8291_7_gram12_left.bind (run row8291Orientation.signs 29 0x82b7b287829672b5b2a58764b2739261ba8076407540b34082407240324072302130b09880a690a4a0647064b0737043b34254a0426032404310)) = box8291_7_gram13_run0 := by decide +kernel

private theorem box8291_7_gram13_run : box8291_7_gram12_left.bind (run row8291Orientation.signs 29 0x82b7b287829672b5b2a58764b2739261ba8076407540b34082407240324072302130b09880a690a4a0647064b0737043b34254a0426032404310) = box8291_7_gram13_run0 :=
  box8291_7_gram13_run0_eq

def box8291_7_gram13 : Tree 12 := .close 29 0x82b7b287829672b5b2a58764b2739261ba8076407540b34082407240324072302130b09880a690a4a0647064b0737043b34254a0426032404310
private theorem box8291_7_gram13_checked : box8291_7_gram13.checkToFrom row8291Orientation.signs (fun _ => false) box8291_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box8291_7_gram13_run (by decide +kernel)

private def box8291_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_7_gram12_right.bind (run row8291Orientation.signs 13 0x7641617076407430713076a970969084608470438041a7404310))).map Grid.toRows)
private def box8291_7_gram14_run0 : Option (Grid 12) := box8291_7_gram14_run0Rows.map Grid.ofRows
private theorem box8291_7_gram14_run0_eq : (box8291_7_gram12_right.bind (run row8291Orientation.signs 13 0x7641617076407430713076a970969084608470438041a7404310)) = box8291_7_gram14_run0 := by decide +kernel

private theorem box8291_7_gram14_run : box8291_7_gram12_right.bind (run row8291Orientation.signs 13 0x7641617076407430713076a970969084608470438041a7404310) = box8291_7_gram14_run0 :=
  box8291_7_gram14_run0_eq

def box8291_7_gram14 : Tree 12 := .close 13 0x7641617076407430713076a970969084608470438041a7404310
private theorem box8291_7_gram14_checked : box8291_7_gram14.checkToFrom row8291Orientation.signs (fun _ => false) box8291_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box8291_7_gram14_run (by decide +kernel)

def box8291_7_gram12 : Tree 12 := .split 15 0x50a276a976987096a2869084a740874080a68296a06492619260a0949064 0 4 (34946562161313) box8291_7_gram13 box8291_7_gram14
private theorem box8291_7_gram12_checked : box8291_7_gram12.checkToFrom row8291Orientation.signs (fun _ => false) box8291_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box8291_7_gram12_run box8291_7_gram12_left_eq box8291_7_gram12_right_eq box8291_7_gram13_checked box8291_7_gram14_checked

private def box8291_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_7_gram11_right.bind (run row8291Orientation.signs 13 0xa286824080628240806282969261926080a690a4a06490625062))).map Grid.toRows)
private def box8291_7_gram15_run0 : Option (Grid 12) := box8291_7_gram15_run0Rows.map Grid.ofRows
private theorem box8291_7_gram15_run0_eq : (box8291_7_gram11_right.bind (run row8291Orientation.signs 13 0xa286824080628240806282969261926080a690a4a06490625062)) = box8291_7_gram15_run0 := by decide +kernel

private theorem box8291_7_gram15_run : box8291_7_gram11_right.bind (run row8291Orientation.signs 13 0xa286824080628240806282969261926080a690a4a06490625062) = box8291_7_gram15_run0 :=
  box8291_7_gram15_run0_eq

private def box8291_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_7_gram15_run0 0 0 0 4 (34946562161313) false).map Grid.toRows)
private def box8291_7_gram15_left : Option (Grid 12) := box8291_7_gram15_leftRows.map Grid.ofRows
private theorem box8291_7_gram15_left_eq : splitChild? row8291Orientation.signs box8291_7_gram15_run0 0 0 0 4 (34946562161313) false = box8291_7_gram15_left := by decide +kernel

private def box8291_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_7_gram15_run0 0 0 0 4 (34946562161313) true).map Grid.toRows)
private def box8291_7_gram15_right : Option (Grid 12) := box8291_7_gram15_rightRows.map Grid.ofRows
private theorem box8291_7_gram15_right_eq : splitChild? row8291Orientation.signs box8291_7_gram15_run0 0 0 0 4 (34946562161313) true = box8291_7_gram15_right := by decide +kernel

private def box8291_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_7_gram15_left.bind (run row8291Orientation.signs 19 0x75b885b785a0754087a950a254a0a740a286a06450a28240a098a28690848064704382404310))).map Grid.toRows)
private def box8291_7_gram16_run0 : Option (Grid 12) := box8291_7_gram16_run0Rows.map Grid.ofRows
private theorem box8291_7_gram16_run0_eq : (box8291_7_gram15_left.bind (run row8291Orientation.signs 19 0x75b885b785a0754087a950a254a0a740a286a06450a28240a098a28690848064704382404310)) = box8291_7_gram16_run0 := by decide +kernel

private theorem box8291_7_gram16_run : box8291_7_gram15_left.bind (run row8291Orientation.signs 19 0x75b885b785a0754087a950a254a0a740a286a06450a28240a098a28690848064704382404310) = box8291_7_gram16_run0 :=
  box8291_7_gram16_run0_eq

def box8291_7_gram16 : Tree 12 := .close 19 0x75b885b785a0754087a950a254a0a740a286a06450a28240a098a28690848064704382404310
private theorem box8291_7_gram16_checked : box8291_7_gram16.checkToFrom row8291Orientation.signs (fun _ => false) box8291_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box8291_7_gram16_run (by decide +kernel)

private def box8291_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_7_gram15_right.bind (run row8291Orientation.signs 32 0x50a4a09454a254725062a0529042926175407240214065a885b7a28672b5b2a542a55074b24354a250a2b34287407540b3978296a2868294a0945074b243704354a280629342904292618240324021404310))).map Grid.toRows)
private def box8291_7_gram17_run0 : Option (Grid 12) := box8291_7_gram17_run0Rows.map Grid.ofRows
private theorem box8291_7_gram17_run0_eq : (box8291_7_gram15_right.bind (run row8291Orientation.signs 32 0x50a4a09454a254725062a0529042926175407240214065a885b7a28672b5b2a542a55074b24354a250a2b34287407540b3978296a2868294a0945074b243704354a280629342904292618240324021404310)) = box8291_7_gram17_run0 := by decide +kernel

private def box8291_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_7_gram17_run0.bind (run row8291Orientation.signs 9 0x50a4a09454a254725062a052904292617540))).map Grid.toRows)
private def box8291_7_gram17_run32 : Option (Grid 12) := box8291_7_gram17_run32Rows.map Grid.ofRows
private theorem box8291_7_gram17_run32_eq : (box8291_7_gram17_run0.bind (run row8291Orientation.signs 9 0x50a4a09454a254725062a052904292617540)) = box8291_7_gram17_run32 := by decide +kernel

private theorem box8291_7_gram17_run : box8291_7_gram15_right.bind (run row8291Orientation.signs 41 0x50a4a09454a254725062a0529042926175407240214065a885b7a28672b5b2a542a55074b24354a250a2b34287407540b3978296a2868294a0945074b243704354a280629342904292618240324021404310) = box8291_7_gram17_run32 :=
  run_from_eq row8291Orientation.signs 32 9 0x50a4a09454a254725062a0529042926175407240214065a885b7a28672b5b2a542a55074b24354a250a2b34287407540b3978296a2868294a0945074b243704354a280629342904292618240324021404310 box8291_7_gram17_run0_eq (box8291_7_gram17_run32_eq)

def box8291_7_gram17 : Tree 12 := .close 41 0x50a4a09454a254725062a0529042926175407240214065a885b7a28672b5b2a542a55074b24354a250a2b34287407540b3978296a2868294a0945074b243704354a280629342904292618240324021404310
private theorem box8291_7_gram17_checked : box8291_7_gram17.checkToFrom row8291Orientation.signs (fun _ => false) box8291_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box8291_7_gram17_run (by decide +kernel)

def box8291_7_gram15 : Tree 12 := .split 13 0xa286824080628240806282969261926080a690a4a06490625062 0 4 (34946562161313) box8291_7_gram16 box8291_7_gram17
private theorem box8291_7_gram15_checked : box8291_7_gram15.checkToFrom row8291Orientation.signs (fun _ => false) box8291_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box8291_7_gram15_run box8291_7_gram15_left_eq box8291_7_gram15_right_eq box8291_7_gram16_checked box8291_7_gram17_checked

def box8291_7_gram11 : Tree 12 := .split 4 0x213090a432404310 0 6 (137144582048527) box8291_7_gram12 box8291_7_gram15
private theorem box8291_7_gram11_checked : box8291_7_gram11.checkToFrom row8291Orientation.signs (fun _ => false) box8291_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box8291_7_gram11_run box8291_7_gram11_left_eq box8291_7_gram11_right_eq box8291_7_gram12_checked box8291_7_gram15_checked

private def box8291_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_7_gram10_right.bind (run row8291Orientation.signs 32 0x40a5a095a0859085507454a280625062a05260525432324095a865a885b753b7b38783a6a28642a595a482946374507454a2b34263427540324087a976a9a286b2a542a5507454a250a2a792769272407230a0988296a286829470438062904282919261a34180416340324021404310))).map Grid.toRows)
private def box8291_7_gram18_run0 : Option (Grid 12) := box8291_7_gram18_run0Rows.map Grid.ofRows
private theorem box8291_7_gram18_run0_eq : (box8291_7_gram10_right.bind (run row8291Orientation.signs 32 0x40a5a095a0859085507454a280625062a05260525432324095a865a885b753b7b38783a6a28642a595a482946374507454a2b34263427540324087a976a9a286b2a542a5507454a250a2a792769272407230a0988296a286829470438062904282919261a34180416340324021404310)) = box8291_7_gram18_run0 := by decide +kernel

private def box8291_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_7_gram18_run0.bind (run row8291Orientation.signs 24 0x40a5a095a0859085507454a280625062a05260525432324095a865a885b753b7b38783a6a28642a595a4829463745074))).map Grid.toRows)
private def box8291_7_gram18_run32 : Option (Grid 12) := box8291_7_gram18_run32Rows.map Grid.ofRows
private theorem box8291_7_gram18_run32_eq : (box8291_7_gram18_run0.bind (run row8291Orientation.signs 24 0x40a5a095a0859085507454a280625062a05260525432324095a865a885b753b7b38783a6a28642a595a4829463745074)) = box8291_7_gram18_run32 := by decide +kernel

private theorem box8291_7_gram18_run : box8291_7_gram10_right.bind (run row8291Orientation.signs 56 0x40a5a095a0859085507454a280625062a05260525432324095a865a885b753b7b38783a6a28642a595a482946374507454a2b34263427540324087a976a9a286b2a542a5507454a250a2a792769272407230a0988296a286829470438062904282919261a34180416340324021404310) = box8291_7_gram18_run32 :=
  run_from_eq row8291Orientation.signs 32 24 0x40a5a095a0859085507454a280625062a05260525432324095a865a885b753b7b38783a6a28642a595a482946374507454a2b34263427540324087a976a9a286b2a542a5507454a250a2a792769272407230a0988296a286829470438062904282919261a34180416340324021404310 box8291_7_gram18_run0_eq (box8291_7_gram18_run32_eq)

def box8291_7_gram18 : Tree 12 := .close 56 0x40a5a095a0859085507454a280625062a05260525432324095a865a885b753b7b38783a6a28642a595a482946374507454a2b34263427540324087a976a9a286b2a542a5507454a250a2a792769272407230a0988296a286829470438062904282919261a34180416340324021404310
private theorem box8291_7_gram18_checked : box8291_7_gram18.checkToFrom row8291Orientation.signs (fun _ => false) box8291_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box8291_7_gram18_run (by decide +kernel)

def box8291_7_gram10 : Tree 12 := .split 1 0x9062 0 4 (48746522849847) box8291_7_gram11 box8291_7_gram18
private theorem box8291_7_gram10_checked : box8291_7_gram10.checkToFrom row8291Orientation.signs (fun _ => false) box8291_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box8291_7_gram10_run box8291_7_gram10_left_eq box8291_7_gram10_right_eq box8291_7_gram11_checked box8291_7_gram18_checked

private def box8291_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_7_gram9_right.bind (run row8291Orientation.signs 32 0xb054b073704354a24372b34270425042432154a0b4802130a28642a550a482647254b073704354a280624062b0527542b342a04260425042754082403240214072304320a286b2a542a582647054724354a250a280624062a04260424321829072402130a28642a580628290729032404310a2869286829480949062406260428290928642a58094a286906282909286906282909286908482a0a09880a68094a0649062))).map Grid.toRows)
private def box8291_7_gram19_run0 : Option (Grid 12) := box8291_7_gram19_run0Rows.map Grid.ofRows
private theorem box8291_7_gram19_run0_eq : (box8291_7_gram9_right.bind (run row8291Orientation.signs 32 0xb054b073704354a24372b34270425042432154a0b4802130a28642a550a482647254b073704354a280624062b0527542b342a04260425042754082403240214072304320a286b2a542a582647054724354a250a280624062a04260424321829072402130a28642a580628290729032404310a2869286829480949062406260428290928642a58094a286906282909286906282909286908482a0a09880a68094a0649062)) = box8291_7_gram19_run0 := by decide +kernel

private def box8291_7_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_7_gram19_run0.bind (run row8291Orientation.signs 32 0xb054b073704354a24372b34270425042432154a0b4802130a28642a550a482647254b073704354a280624062b0527542b342a04260425042754082403240214072304320a286b2a542a582647054724354a250a280624062a04260424321829072402130))).map Grid.toRows)
private def box8291_7_gram19_run32 : Option (Grid 12) := box8291_7_gram19_run32Rows.map Grid.ofRows
private theorem box8291_7_gram19_run32_eq : (box8291_7_gram19_run0.bind (run row8291Orientation.signs 32 0xb054b073704354a24372b34270425042432154a0b4802130a28642a550a482647254b073704354a280624062b0527542b342a04260425042754082403240214072304320a286b2a542a582647054724354a250a280624062a04260424321829072402130)) = box8291_7_gram19_run32 := by decide +kernel

private def box8291_7_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_7_gram19_run32.bind (run row8291Orientation.signs 18 0xb054b073704354a24372b34270425042432154a0b4802130a28642a550a482647254b073))).map Grid.toRows)
private def box8291_7_gram19_run64 : Option (Grid 12) := box8291_7_gram19_run64Rows.map Grid.ofRows
private theorem box8291_7_gram19_run64_eq : (box8291_7_gram19_run32.bind (run row8291Orientation.signs 18 0xb054b073704354a24372b34270425042432154a0b4802130a28642a550a482647254b073)) = box8291_7_gram19_run64 := by decide +kernel

private theorem box8291_7_gram19_run : box8291_7_gram9_right.bind (run row8291Orientation.signs 82 0xb054b073704354a24372b34270425042432154a0b4802130a28642a550a482647254b073704354a280624062b0527542b342a04260425042754082403240214072304320a286b2a542a582647054724354a250a280624062a04260424321829072402130a28642a580628290729032404310a2869286829480949062406260428290928642a58094a286906282909286906282909286908482a0a09880a68094a0649062) = box8291_7_gram19_run64 :=
  run_from_eq row8291Orientation.signs 32 50 0xb054b073704354a24372b34270425042432154a0b4802130a28642a550a482647254b073704354a280624062b0527542b342a04260425042754082403240214072304320a286b2a542a582647054724354a250a280624062a04260424321829072402130a28642a580628290729032404310a2869286829480949062406260428290928642a58094a286906282909286906282909286908482a0a09880a68094a0649062 box8291_7_gram19_run0_eq (run_from_eq row8291Orientation.signs 32 18 0xb054b073704354a24372b34270425042432154a0b4802130a28642a550a482647254b073704354a280624062b0527542b342a04260425042754082403240214072304320a286b2a542a582647054724354a250a280624062a04260424321829072402130 box8291_7_gram19_run32_eq (box8291_7_gram19_run64_eq))

def box8291_7_gram19 : Tree 12 := .close 82 0xb054b073704354a24372b34270425042432154a0b4802130a28642a550a482647254b073704354a280624062b0527542b342a04260425042754082403240214072304320a286b2a542a582647054724354a250a280624062a04260424321829072402130a28642a580628290729032404310a2869286829480949062406260428290928642a58094a286906282909286906282909286908482a0a09880a68094a0649062
private theorem box8291_7_gram19_checked : box8291_7_gram19.checkToFrom row8291Orientation.signs (fun _ => false) box8291_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box8291_7_gram19_run (by decide +kernel)

def box8291_7_gram9 : Tree 12 := .split 0 0x0 0 6 (160344178163677) box8291_7_gram10 box8291_7_gram19
private theorem box8291_7_gram9_checked : box8291_7_gram9.checkToFrom row8291Orientation.signs (fun _ => false) box8291_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box8291_7_gram9_run box8291_7_gram9_left_eq box8291_7_gram9_right_eq box8291_7_gram10_checked box8291_7_gram19_checked

private def box8291_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_7_gram8_right.bind (run row8291Orientation.signs 32 0x50a8509885b795a485a454a250a280627542a042604287907240a28672b5b2a542a582949084b243704354a28062754032404310b3878296a28642a5829454a250a2604292618041403187907290834021404310a28642a58296a28682949084704392618041403121404310809490626042a04140314310))).map Grid.toRows)
private def box8291_7_gram20_run0 : Option (Grid 12) := box8291_7_gram20_run0Rows.map Grid.ofRows
private theorem box8291_7_gram20_run0_eq : (box8291_7_gram8_right.bind (run row8291Orientation.signs 32 0x50a8509885b795a485a454a250a280627542a042604287907240a28672b5b2a542a582949084b243704354a28062754032404310b3878296a28642a5829454a250a2604292618041403187907290834021404310a28642a58296a28682949084704392618041403121404310809490626042a04140314310)) = box8291_7_gram20_run0 := by decide +kernel

private def box8291_7_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_7_gram20_run0.bind (run row8291Orientation.signs 28 0x50a8509885b795a485a454a250a280627542a042604287907240a28672b5b2a542a582949084b243704354a28062754032404310b3878296))).map Grid.toRows)
private def box8291_7_gram20_run32 : Option (Grid 12) := box8291_7_gram20_run32Rows.map Grid.ofRows
private theorem box8291_7_gram20_run32_eq : (box8291_7_gram20_run0.bind (run row8291Orientation.signs 28 0x50a8509885b795a485a454a250a280627542a042604287907240a28672b5b2a542a582949084b243704354a28062754032404310b3878296)) = box8291_7_gram20_run32 := by decide +kernel

private theorem box8291_7_gram20_run : box8291_7_gram8_right.bind (run row8291Orientation.signs 60 0x50a8509885b795a485a454a250a280627542a042604287907240a28672b5b2a542a582949084b243704354a28062754032404310b3878296a28642a5829454a250a2604292618041403187907290834021404310a28642a58296a28682949084704392618041403121404310809490626042a04140314310) = box8291_7_gram20_run32 :=
  run_from_eq row8291Orientation.signs 32 28 0x50a8509885b795a485a454a250a280627542a042604287907240a28672b5b2a542a582949084b243704354a28062754032404310b3878296a28642a5829454a250a2604292618041403187907290834021404310a28642a58296a28682949084704392618041403121404310809490626042a04140314310 box8291_7_gram20_run0_eq (box8291_7_gram20_run32_eq)

def box8291_7_gram20 : Tree 12 := .close 60 0x50a8509885b795a485a454a250a280627542a042604287907240a28672b5b2a542a582949084b243704354a28062754032404310b3878296a28642a5829454a250a2604292618041403187907290834021404310a28642a58296a28682949084704392618041403121404310809490626042a04140314310
private theorem box8291_7_gram20_checked : box8291_7_gram20.checkToFrom row8291Orientation.signs (fun _ => false) box8291_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box8291_7_gram20_run (by decide +kernel)

def box8291_7_gram8 : Tree 12 := .split 1 0x4061 0 4 (76346444226914) box8291_7_gram9 box8291_7_gram20
private theorem box8291_7_gram8_checked : box8291_7_gram8.checkToFrom row8291Orientation.signs (fun _ => false) box8291_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box8291_7_gram8_run box8291_7_gram8_left_eq box8291_7_gram8_right_eq box8291_7_gram9_checked box8291_7_gram20_checked

def box8291_7_gram0 : Tree 12 := .split 15 0x70314021214032107143437187a9b4a892a682a6a28651a4a8648341a041 0 6 (113944985933378) box8291_7_gram1 box8291_7_gram8
private theorem box8291_7_gram0_checked : box8291_7_gram0.checkToFrom row8291Orientation.signs (fun _ => false) box8291_7_start = true :=
  Tree.checkToFrom_split_eq box8291_7_gram0_run box8291_7_gram0_left_eq box8291_7_gram0_right_eq box8291_7_gram1_checked box8291_7_gram8_checked

def box8291_7 : CoherenceTree 12 := .box box8291_7_gram0

theorem box8291_7_checked : box8291_7.withAngles row8291Pattern row8291Orientation.signs row8291Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8291Pattern) (s := row8291Orientation.signs) (cuts := row8291Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box8291_7_gram0)
    box8291_7_start_eq box8291_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
