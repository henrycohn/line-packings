module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30503Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30503Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30503_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30503Pattern row30503Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box30503_8_start : Option (Grid 12) := box30503_8_startRows.map Grid.ofRows
private theorem box30503_8_start_eq : (some (angleStart row30503Pattern row30503Cuts (209329421742506, 209698857649439))) = box30503_8_start := by decide +kernel

private def box30503_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_8_start.bind (run row30503Orientation.signs 19 0x5386819391633160852071203298508670923190928085205086809390638597539690868763))).map Grid.toRows)
private def box30503_8_gram0_run0 : Option (Grid 12) := box30503_8_gram0_run0Rows.map Grid.ofRows
private theorem box30503_8_gram0_run0_eq : (box30503_8_start.bind (run row30503Orientation.signs 19 0x5386819391633160852071203298508670923190928085205086809390638597539690868763)) = box30503_8_gram0_run0 := by decide +kernel

private theorem box30503_8_gram0_run : box30503_8_start.bind (run row30503Orientation.signs 19 0x5386819391633160852071203298508670923190928085205086809390638597539690868763) = box30503_8_gram0_run0 :=
  box30503_8_gram0_run0_eq

private def box30503_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30503Orientation.signs box30503_8_gram0_run0 0 0 2 3 (107435080914858) false).map Grid.toRows)
private def box30503_8_gram0_left : Option (Grid 12) := box30503_8_gram0_leftRows.map Grid.ofRows
private theorem box30503_8_gram0_left_eq : splitChild? row30503Orientation.signs box30503_8_gram0_run0 0 0 2 3 (107435080914858) false = box30503_8_gram0_left := by decide +kernel

private def box30503_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30503Orientation.signs box30503_8_gram0_run0 0 0 2 3 (107435080914858) true).map Grid.toRows)
private def box30503_8_gram0_right : Option (Grid 12) := box30503_8_gram0_rightRows.map Grid.ofRows
private theorem box30503_8_gram0_right_eq : splitChild? row30503Orientation.signs box30503_8_gram0_run0 0 0 2 3 (107435080914858) true = box30503_8_gram0_right := by decide +kernel

private def box30503_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_8_gram0_left.bind (run row30503Orientation.signs 6 0x215353623298826321632130))).map Grid.toRows)
private def box30503_8_gram1_run0 : Option (Grid 12) := box30503_8_gram1_run0Rows.map Grid.ofRows
private theorem box30503_8_gram1_run0_eq : (box30503_8_gram0_left.bind (run row30503Orientation.signs 6 0x215353623298826321632130)) = box30503_8_gram1_run0 := by decide +kernel

private theorem box30503_8_gram1_run : box30503_8_gram0_left.bind (run row30503Orientation.signs 6 0x215353623298826321632130) = box30503_8_gram1_run0 :=
  box30503_8_gram1_run0_eq

def box30503_8_gram1 : Tree 12 := .close 6 0x215353623298826321632130
private theorem box30503_8_gram1_checked : box30503_8_gram1.checkToFrom row30503Orientation.signs (fun _ => false) box30503_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box30503_8_gram1_run (by decide +kernel)

private def box30503_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_8_gram0_right.bind (run row30503Orientation.signs 1 0xb098))).map Grid.toRows)
private def box30503_8_gram2_run0 : Option (Grid 12) := box30503_8_gram2_run0Rows.map Grid.ofRows
private theorem box30503_8_gram2_run0_eq : (box30503_8_gram0_right.bind (run row30503Orientation.signs 1 0xb098)) = box30503_8_gram2_run0 := by decide +kernel

private theorem box30503_8_gram2_run : box30503_8_gram0_right.bind (run row30503Orientation.signs 1 0xb098) = box30503_8_gram2_run0 :=
  box30503_8_gram2_run0_eq

private def box30503_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30503Orientation.signs box30503_8_gram2_run0 0 0 2 3 (132691012666952) false).map Grid.toRows)
private def box30503_8_gram2_left : Option (Grid 12) := box30503_8_gram2_leftRows.map Grid.ofRows
private theorem box30503_8_gram2_left_eq : splitChild? row30503Orientation.signs box30503_8_gram2_run0 0 0 2 3 (132691012666952) false = box30503_8_gram2_left := by decide +kernel

private def box30503_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30503Orientation.signs box30503_8_gram2_run0 0 0 2 3 (132691012666952) true).map Grid.toRows)
private def box30503_8_gram2_right : Option (Grid 12) := box30503_8_gram2_rightRows.map Grid.ofRows
private theorem box30503_8_gram2_right_eq : splitChild? row30503Orientation.signs box30503_8_gram2_run0 0 0 2 3 (132691012666952) true = box30503_8_gram2_right := by decide +kernel

private def box30503_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_8_gram2_left.bind (run row30503Orientation.signs 23 0x439191b5b160b082b652b197b695b295b98271604297b0979586b795b295856397537692b9827032503292305320))).map Grid.toRows)
private def box30503_8_gram3_run0 : Option (Grid 12) := box30503_8_gram3_run0Rows.map Grid.ofRows
private theorem box30503_8_gram3_run0_eq : (box30503_8_gram2_left.bind (run row30503Orientation.signs 23 0x439191b5b160b082b652b197b695b295b98271604297b0979586b795b295856397537692b9827032503292305320)) = box30503_8_gram3_run0 := by decide +kernel

private theorem box30503_8_gram3_run : box30503_8_gram2_left.bind (run row30503Orientation.signs 23 0x439191b5b160b082b652b197b695b295b98271604297b0979586b795b295856397537692b9827032503292305320) = box30503_8_gram3_run0 :=
  box30503_8_gram3_run0_eq

private def box30503_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30503Orientation.signs box30503_8_gram3_run0 0 0 2 3 (120063046790905) false).map Grid.toRows)
private def box30503_8_gram3_left : Option (Grid 12) := box30503_8_gram3_leftRows.map Grid.ofRows
private theorem box30503_8_gram3_left_eq : splitChild? row30503Orientation.signs box30503_8_gram3_run0 0 0 2 3 (120063046790905) false = box30503_8_gram3_left := by decide +kernel

private def box30503_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30503Orientation.signs box30503_8_gram3_run0 0 0 2 3 (120063046790905) true).map Grid.toRows)
private def box30503_8_gram3_right : Option (Grid 12) := box30503_8_gram3_rightRows.map Grid.ofRows
private theorem box30503_8_gram3_right_eq : splitChild? row30503Orientation.signs box30503_8_gram3_run0 0 0 2 3 (120063046790905) true = box30503_8_gram3_right := by decide +kernel

private def box30503_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_8_gram3_left.bind (run row30503Orientation.signs 32 0x97417160712074ba91b5b795916321639753b492b982b18275627632428161802180316021609586318681b5b2959265826580939563856381639063765342536153536260527032603250325320))).map Grid.toRows)
private def box30503_8_gram4_run0 : Option (Grid 12) := box30503_8_gram4_run0Rows.map Grid.ofRows
private theorem box30503_8_gram4_run0_eq : (box30503_8_gram3_left.bind (run row30503Orientation.signs 32 0x97417160712074ba91b5b795916321639753b492b982b18275627632428161802180316021609586318681b5b2959265826580939563856381639063765342536153536260527032603250325320)) = box30503_8_gram4_run0 := by decide +kernel

private def box30503_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_8_gram4_run0.bind (run row30503Orientation.signs 7 0x97417160712074ba91b5b7959163))).map Grid.toRows)
private def box30503_8_gram4_run32 : Option (Grid 12) := box30503_8_gram4_run32Rows.map Grid.ofRows
private theorem box30503_8_gram4_run32_eq : (box30503_8_gram4_run0.bind (run row30503Orientation.signs 7 0x97417160712074ba91b5b7959163)) = box30503_8_gram4_run32 := by decide +kernel

private theorem box30503_8_gram4_run : box30503_8_gram3_left.bind (run row30503Orientation.signs 39 0x97417160712074ba91b5b795916321639753b492b982b18275627632428161802180316021609586318681b5b2959265826580939563856381639063765342536153536260527032603250325320) = box30503_8_gram4_run32 :=
  run_from_eq row30503Orientation.signs 32 7 0x97417160712074ba91b5b795916321639753b492b982b18275627632428161802180316021609586318681b5b2959265826580939563856381639063765342536153536260527032603250325320 box30503_8_gram4_run0_eq (box30503_8_gram4_run32_eq)

def box30503_8_gram4 : Tree 12 := .close 39 0x97417160712074ba91b5b795916321639753b492b982b18275627632428161802180316021609586318681b5b2959265826580939563856381639063765342536153536260527032603250325320
private theorem box30503_8_gram4_checked : box30503_8_gram4.checkToFrom row30503Orientation.signs (fun _ => false) box30503_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box30503_8_gram4_run (by decide +kernel)

private def box30503_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_8_gram3_right.bind (run row30503Orientation.signs 32 0x761071baa1b9b7a9a197b195617571949174a9549783876374915471763171603160312074baa5b9617571949174a954b492b9825471b16074baa5b942977194b49274ba429791b5a974b792b492b680428074bab2954295b7927592b492b9824051543142802180b160716031603120a597b295429580939783876390638792b9826052503243914091b051543121805497958691b581b5b295856382639753b982907253627632703292305320))).map Grid.toRows)
private def box30503_8_gram5_run0 : Option (Grid 12) := box30503_8_gram5_run0Rows.map Grid.ofRows
private theorem box30503_8_gram5_run0_eq : (box30503_8_gram3_right.bind (run row30503Orientation.signs 32 0x761071baa1b9b7a9a197b195617571949174a9549783876374915471763171603160312074baa5b9617571949174a954b492b9825471b16074baa5b942977194b49274ba429791b5a974b792b492b680428074bab2954295b7927592b492b9824051543142802180b160716031603120a597b295429580939783876390638792b9826052503243914091b051543121805497958691b581b5b295856382639753b982907253627632703292305320)) = box30503_8_gram5_run0 := by decide +kernel

private def box30503_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_8_gram5_run0.bind (run row30503Orientation.signs 32 0x761071baa1b9b7a9a197b195617571949174a9549783876374915471763171603160312074baa5b9617571949174a954b492b9825471b16074baa5b942977194b49274ba429791b5a974b792b492b680428074bab2954295b7927592b492b9824051543142802180b16071603160))).map Grid.toRows)
private def box30503_8_gram5_run32 : Option (Grid 12) := box30503_8_gram5_run32Rows.map Grid.ofRows
private theorem box30503_8_gram5_run32_eq : (box30503_8_gram5_run0.bind (run row30503Orientation.signs 32 0x761071baa1b9b7a9a197b195617571949174a9549783876374915471763171603160312074baa5b9617571949174a954b492b9825471b16074baa5b942977194b49274ba429791b5a974b792b492b680428074bab2954295b7927592b492b9824051543142802180b16071603160)) = box30503_8_gram5_run32 := by decide +kernel

private def box30503_8_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_8_gram5_run32.bind (run row30503Orientation.signs 23 0x761071baa1b9b7a9a197b195617571949174a9549783876374915471763171603160312074baa5b9617571949174))).map Grid.toRows)
private def box30503_8_gram5_run64 : Option (Grid 12) := box30503_8_gram5_run64Rows.map Grid.ofRows
private theorem box30503_8_gram5_run64_eq : (box30503_8_gram5_run32.bind (run row30503Orientation.signs 23 0x761071baa1b9b7a9a197b195617571949174a9549783876374915471763171603160312074baa5b9617571949174)) = box30503_8_gram5_run64 := by decide +kernel

private theorem box30503_8_gram5_run : box30503_8_gram3_right.bind (run row30503Orientation.signs 87 0x761071baa1b9b7a9a197b195617571949174a9549783876374915471763171603160312074baa5b9617571949174a954b492b9825471b16074baa5b942977194b49274ba429791b5a974b792b492b680428074bab2954295b7927592b492b9824051543142802180b160716031603120a597b295429580939783876390638792b9826052503243914091b051543121805497958691b581b5b295856382639753b982907253627632703292305320) = box30503_8_gram5_run64 :=
  run_from_eq row30503Orientation.signs 32 55 0x761071baa1b9b7a9a197b195617571949174a9549783876374915471763171603160312074baa5b9617571949174a954b492b9825471b16074baa5b942977194b49274ba429791b5a974b792b492b680428074bab2954295b7927592b492b9824051543142802180b160716031603120a597b295429580939783876390638792b9826052503243914091b051543121805497958691b581b5b295856382639753b982907253627632703292305320 box30503_8_gram5_run0_eq (run_from_eq row30503Orientation.signs 32 23 0x761071baa1b9b7a9a197b195617571949174a9549783876374915471763171603160312074baa5b9617571949174a954b492b9825471b16074baa5b942977194b49274ba429791b5a974b792b492b680428074bab2954295b7927592b492b9824051543142802180b16071603160 box30503_8_gram5_run32_eq (box30503_8_gram5_run64_eq))

def box30503_8_gram5 : Tree 12 := .close 87 0x761071baa1b9b7a9a197b195617571949174a9549783876374915471763171603160312074baa5b9617571949174a954b492b9825471b16074baa5b942977194b49274ba429791b5a974b792b492b680428074bab2954295b7927592b492b9824051543142802180b160716031603120a597b295429580939783876390638792b9826052503243914091b051543121805497958691b581b5b295856382639753b982907253627632703292305320
private theorem box30503_8_gram5_checked : box30503_8_gram5.checkToFrom row30503Orientation.signs (fun _ => false) box30503_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box30503_8_gram5_run (by decide +kernel)

def box30503_8_gram3 : Tree 12 := .split 23 0x439191b5b160b082b652b197b695b295b98271604297b0979586b795b295856397537692b9827032503292305320 2 3 (120063046790905) box30503_8_gram4 box30503_8_gram5
private theorem box30503_8_gram3_checked : box30503_8_gram3.checkToFrom row30503Orientation.signs (fun _ => false) box30503_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box30503_8_gram3_run box30503_8_gram3_left_eq box30503_8_gram3_right_eq box30503_8_gram4_checked box30503_8_gram5_checked

private def box30503_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_8_gram2_right.bind (run row30503Orientation.signs 1 0x6032))).map Grid.toRows)
private def box30503_8_gram6_run0 : Option (Grid 12) := box30503_8_gram6_run0Rows.map Grid.ofRows
private theorem box30503_8_gram6_run0_eq : (box30503_8_gram2_right.bind (run row30503Orientation.signs 1 0x6032)) = box30503_8_gram6_run0 := by decide +kernel

private theorem box30503_8_gram6_run : box30503_8_gram2_right.bind (run row30503Orientation.signs 1 0x6032) = box30503_8_gram6_run0 :=
  box30503_8_gram6_run0_eq

def box30503_8_gram6 : Tree 12 := .close 1 0x6032
private theorem box30503_8_gram6_checked : box30503_8_gram6.checkToFrom row30503Orientation.signs (fun _ => false) box30503_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box30503_8_gram6_run (by decide +kernel)

def box30503_8_gram2 : Tree 12 := .split 1 0xb098 2 3 (132691012666952) box30503_8_gram3 box30503_8_gram6
private theorem box30503_8_gram2_checked : box30503_8_gram2.checkToFrom row30503Orientation.signs (fun _ => false) box30503_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box30503_8_gram2_run box30503_8_gram2_left_eq box30503_8_gram2_right_eq box30503_8_gram3_checked box30503_8_gram6_checked

def box30503_8_gram0 : Tree 12 := .split 19 0x5386819391633160852071203298508670923190928085205086809390638597539690868763 2 3 (107435080914858) box30503_8_gram1 box30503_8_gram2
private theorem box30503_8_gram0_checked : box30503_8_gram0.checkToFrom row30503Orientation.signs (fun _ => false) box30503_8_start = true :=
  Tree.checkToFrom_split_eq box30503_8_gram0_run box30503_8_gram0_left_eq box30503_8_gram0_right_eq box30503_8_gram1_checked box30503_8_gram2_checked

def box30503_8 : CoherenceTree 12 := .box box30503_8_gram0

theorem box30503_8_checked : box30503_8.withAngles row30503Pattern row30503Orientation.signs row30503Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30503Pattern) (s := row30503Orientation.signs) (cuts := row30503Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box30503_8_gram0)
    box30503_8_start_eq box30503_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
