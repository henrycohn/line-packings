module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram1518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1504_right.bind (run row27686Orientation.signs 5 0x92304031327043717031))).map Grid.toRows)
private def box27686_30_gram1518_run0 : Option (Grid 12) := box27686_30_gram1518_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1518_run0_eq : (box27686_30_gram1504_right.bind (run row27686Orientation.signs 5 0x92304031327043717031)) = box27686_30_gram1518_run0 := by decide +kernel

private theorem box27686_30_gram1518_run : box27686_30_gram1504_right.bind (run row27686Orientation.signs 5 0x92304031327043717031) = box27686_30_gram1518_run0 :=
  box27686_30_gram1518_run0_eq

private def box27686_30_gram1518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1518_run0 0 0 1 10 (108467895340888) false).map Grid.toRows)
private def box27686_30_gram1518_left : Option (Grid 12) := box27686_30_gram1518_leftRows.map Grid.ofRows
private theorem box27686_30_gram1518_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1518_run0 0 0 1 10 (108467895340888) false = box27686_30_gram1518_left := by decide +kernel

private def box27686_30_gram1518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1518_run0 0 0 1 10 (108467895340888) true).map Grid.toRows)
private def box27686_30_gram1518_right : Option (Grid 12) := box27686_30_gram1518_rightRows.map Grid.ofRows
private theorem box27686_30_gram1518_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1518_run0 0 0 1 10 (108467895340888) true = box27686_30_gram1518_right := by decide +kernel

private def box27686_30_gram1519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1518_left.bind (run row27686Orientation.signs 8 0x9840849398308473807387a187a3a371))).map Grid.toRows)
private def box27686_30_gram1519_run0 : Option (Grid 12) := box27686_30_gram1519_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1519_run0_eq : (box27686_30_gram1518_left.bind (run row27686Orientation.signs 8 0x9840849398308473807387a187a3a371)) = box27686_30_gram1519_run0 := by decide +kernel

private theorem box27686_30_gram1519_run : box27686_30_gram1518_left.bind (run row27686Orientation.signs 8 0x9840849398308473807387a187a3a371) = box27686_30_gram1519_run0 :=
  box27686_30_gram1519_run0_eq

private def box27686_30_gram1519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1519_run0 0 0 1 7 (-62734214503372) false).map Grid.toRows)
private def box27686_30_gram1519_left : Option (Grid 12) := box27686_30_gram1519_leftRows.map Grid.ofRows
private theorem box27686_30_gram1519_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1519_run0 0 0 1 7 (-62734214503372) false = box27686_30_gram1519_left := by decide +kernel

private def box27686_30_gram1519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1519_run0 0 0 1 7 (-62734214503372) true).map Grid.toRows)
private def box27686_30_gram1519_right : Option (Grid 12) := box27686_30_gram1519_rightRows.map Grid.ofRows
private theorem box27686_30_gram1519_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1519_run0 0 0 1 7 (-62734214503372) true = box27686_30_gram1519_right := by decide +kernel

private def box27686_30_gram1520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1519_left.bind (run row27686Orientation.signs 32 0x9731719491749783917387a18741819397839873917387a1847187419731917481939783917387a1874191748493819397839843847198a084a0a9408493a983a0738073914387a1a47143717031))).map Grid.toRows)
private def box27686_30_gram1520_run0 : Option (Grid 12) := box27686_30_gram1520_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1520_run0_eq : (box27686_30_gram1519_left.bind (run row27686Orientation.signs 32 0x9731719491749783917387a18741819397839873917387a1847187419731917481939783917387a1874191748493819397839843847198a084a0a9408493a983a0738073914387a1a47143717031)) = box27686_30_gram1520_run0 := by decide +kernel

private def box27686_30_gram1520_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1520_run0.bind (run row27686Orientation.signs 7 0x9731719491749783917387a18741))).map Grid.toRows)
private def box27686_30_gram1520_run32 : Option (Grid 12) := box27686_30_gram1520_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1520_run32_eq : (box27686_30_gram1520_run0.bind (run row27686Orientation.signs 7 0x9731719491749783917387a18741)) = box27686_30_gram1520_run32 := by decide +kernel

private theorem box27686_30_gram1520_run : box27686_30_gram1519_left.bind (run row27686Orientation.signs 39 0x9731719491749783917387a18741819397839873917387a1847187419731917481939783917387a1874191748493819397839843847198a084a0a9408493a983a0738073914387a1a47143717031) = box27686_30_gram1520_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x9731719491749783917387a18741819397839873917387a1847187419731917481939783917387a1874191748493819397839843847198a084a0a9408493a983a0738073914387a1a47143717031 box27686_30_gram1520_run0_eq (box27686_30_gram1520_run32_eq)

def box27686_30_gram1520 : Tree 12 := .close 39 0x9731719491749783917387a18741819397839873917387a1847187419731917481939783917387a1874191748493819397839843847198a084a0a9408493a983a0738073914387a1a47143717031
private theorem box27686_30_gram1520_checked : box27686_30_gram1520.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1519_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1520_run (by decide +kernel)

private def box27686_30_gram1521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1519_right.bind (run row27686Orientation.signs 32 0x9174978387a18193b1839173b3989174978387a19840b794819391738471984091749783807387a1819391739174978387a1819391739174978387a19840819352739843637284a1534184a0849381938073765363725471537140313270984084a787a38493a0738073914387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_30_gram1521_run0 : Option (Grid 12) := box27686_30_gram1521_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1521_run0_eq : (box27686_30_gram1519_right.bind (run row27686Orientation.signs 32 0x9174978387a18193b1839173b3989174978387a19840b794819391738471984091749783807387a1819391739174978387a1819391739174978387a19840819352739843637284a1534184a0849381938073765363725471537140313270984084a787a38493a0738073914387a175a1a471a37143717031)) = box27686_30_gram1521_run0 := by decide +kernel

private def box27686_30_gram1521_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1521_run0.bind (run row27686Orientation.signs 28 0x9174978387a18193b1839173b3989174978387a19840b794819391738471984091749783807387a1819391739174978387a1819391739174))).map Grid.toRows)
private def box27686_30_gram1521_run32 : Option (Grid 12) := box27686_30_gram1521_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1521_run32_eq : (box27686_30_gram1521_run0.bind (run row27686Orientation.signs 28 0x9174978387a18193b1839173b3989174978387a19840b794819391738471984091749783807387a1819391739174978387a1819391739174)) = box27686_30_gram1521_run32 := by decide +kernel

private theorem box27686_30_gram1521_run : box27686_30_gram1519_right.bind (run row27686Orientation.signs 60 0x9174978387a18193b1839173b3989174978387a19840b794819391738471984091749783807387a1819391739174978387a1819391739174978387a19840819352739843637284a1534184a0849381938073765363725471537140313270984084a787a38493a0738073914387a175a1a471a37143717031) = box27686_30_gram1521_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x9174978387a18193b1839173b3989174978387a19840b794819391738471984091749783807387a1819391739174978387a1819391739174978387a19840819352739843637284a1534184a0849381938073765363725471537140313270984084a787a38493a0738073914387a175a1a471a37143717031 box27686_30_gram1521_run0_eq (box27686_30_gram1521_run32_eq)

private def box27686_30_gram1521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1521_run32 0 0 3 7 (62869152204140) false).map Grid.toRows)
private def box27686_30_gram1521_left : Option (Grid 12) := box27686_30_gram1521_leftRows.map Grid.ofRows
private theorem box27686_30_gram1521_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1521_run32 0 0 3 7 (62869152204140) false = box27686_30_gram1521_left := by decide +kernel

private def box27686_30_gram1521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1521_run32 0 0 3 7 (62869152204140) true).map Grid.toRows)
private def box27686_30_gram1521_right : Option (Grid 12) := box27686_30_gram1521_rightRows.map Grid.ofRows
private theorem box27686_30_gram1521_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1521_run32 0 0 3 7 (62869152204140) true = box27686_30_gram1521_right := by decide +kernel

private def box27686_30_gram1522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1521_left.bind (run row27686Orientation.signs 32 0x8562826185418621849086b961a996b896a561a5a685917481939783827391738073a653635287a185a19571854197318621984086b996b896a561a5a97491748193978382735273917321738073a653635287a19571847197319031403186213270984061a5917484938193a983978382735273917321738073a65363528471a37153714371903170313270))).map Grid.toRows)
private def box27686_30_gram1522_run0 : Option (Grid 12) := box27686_30_gram1522_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1522_run0_eq : (box27686_30_gram1521_left.bind (run row27686Orientation.signs 32 0x8562826185418621849086b961a996b896a561a5a685917481939783827391738073a653635287a185a19571854197318621984086b996b896a561a5a97491748193978382735273917321738073a653635287a19571847197319031403186213270984061a5917484938193a983978382735273917321738073a65363528471a37153714371903170313270)) = box27686_30_gram1522_run0 := by decide +kernel

private def box27686_30_gram1522_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1522_run0.bind (run row27686Orientation.signs 32 0x8562826185418621849086b961a996b896a561a5a685917481939783827391738073a653635287a185a19571854197318621984086b996b896a561a5a9749174819397838273527391732173))).map Grid.toRows)
private def box27686_30_gram1522_run32 : Option (Grid 12) := box27686_30_gram1522_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1522_run32_eq : (box27686_30_gram1522_run0.bind (run row27686Orientation.signs 32 0x8562826185418621849086b961a996b896a561a5a685917481939783827391738073a653635287a185a19571854197318621984086b996b896a561a5a9749174819397838273527391732173)) = box27686_30_gram1522_run32 := by decide +kernel

private def box27686_30_gram1522_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1522_run32.bind (run row27686Orientation.signs 6 0x8562826185418621849086b9))).map Grid.toRows)
private def box27686_30_gram1522_run64 : Option (Grid 12) := box27686_30_gram1522_run64Rows.map Grid.ofRows
private theorem box27686_30_gram1522_run64_eq : (box27686_30_gram1522_run32.bind (run row27686Orientation.signs 6 0x8562826185418621849086b9)) = box27686_30_gram1522_run64 := by decide +kernel

private theorem box27686_30_gram1522_run : box27686_30_gram1521_left.bind (run row27686Orientation.signs 70 0x8562826185418621849086b961a996b896a561a5a685917481939783827391738073a653635287a185a19571854197318621984086b996b896a561a5a97491748193978382735273917321738073a653635287a19571847197319031403186213270984061a5917484938193a983978382735273917321738073a65363528471a37153714371903170313270) = box27686_30_gram1522_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x8562826185418621849086b961a996b896a561a5a685917481939783827391738073a653635287a185a19571854197318621984086b996b896a561a5a97491748193978382735273917321738073a653635287a19571847197319031403186213270984061a5917484938193a983978382735273917321738073a65363528471a37153714371903170313270 box27686_30_gram1522_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x8562826185418621849086b961a996b896a561a5a685917481939783827391738073a653635287a185a19571854197318621984086b996b896a561a5a9749174819397838273527391732173 box27686_30_gram1522_run32_eq (box27686_30_gram1522_run64_eq))

def box27686_30_gram1522 : Tree 12 := .close 70 0x8562826185418621849086b961a996b896a561a5a685917481939783827391738073a653635287a185a19571854197318621984086b996b896a561a5a97491748193978382735273917321738073a653635287a19571847197319031403186213270984061a5917484938193a983978382735273917321738073a65363528471a37153714371903170313270
private theorem box27686_30_gram1522_checked : box27686_30_gram1522.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1521_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1522_run (by decide +kernel)

private def box27686_30_gram1523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1521_right.bind (run row27686Orientation.signs 32 0x52b6b265b281b198b597b297b184917481939783827352739173217387a1b781957184715341973192a032709840b184a974917484938193a9839783a2739173a07380738471437190317031))).map Grid.toRows)
private def box27686_30_gram1523_run0 : Option (Grid 12) := box27686_30_gram1523_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1523_run0_eq : (box27686_30_gram1521_right.bind (run row27686Orientation.signs 32 0x52b6b265b281b198b597b297b184917481939783827352739173217387a1b781957184715341973192a032709840b184a974917484938193a9839783a2739173a07380738471437190317031)) = box27686_30_gram1523_run0 := by decide +kernel

private def box27686_30_gram1523_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1523_run0.bind (run row27686Orientation.signs 6 0x52b6b265b281b198b597b297))).map Grid.toRows)
private def box27686_30_gram1523_run32 : Option (Grid 12) := box27686_30_gram1523_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1523_run32_eq : (box27686_30_gram1523_run0.bind (run row27686Orientation.signs 6 0x52b6b265b281b198b597b297)) = box27686_30_gram1523_run32 := by decide +kernel

private theorem box27686_30_gram1523_run : box27686_30_gram1521_right.bind (run row27686Orientation.signs 38 0x52b6b265b281b198b597b297b184917481939783827352739173217387a1b781957184715341973192a032709840b184a974917484938193a9839783a2739173a07380738471437190317031) = box27686_30_gram1523_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x52b6b265b281b198b597b297b184917481939783827352739173217387a1b781957184715341973192a032709840b184a974917484938193a9839783a2739173a07380738471437190317031 box27686_30_gram1523_run0_eq (box27686_30_gram1523_run32_eq)

def box27686_30_gram1523 : Tree 12 := .close 38 0x52b6b265b281b198b597b297b184917481939783827352739173217387a1b781957184715341973192a032709840b184a974917484938193a9839783a2739173a07380738471437190317031
private theorem box27686_30_gram1523_checked : box27686_30_gram1523.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1521_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1523_run (by decide +kernel)

def box27686_30_gram1521 : Tree 12 := .split 60 0x9174978387a18193b1839173b3989174978387a19840b794819391738471984091749783807387a1819391739174978387a1819391739174978387a19840819352739843637284a1534184a0849381938073765363725471537140313270984084a787a38493a0738073914387a175a1a471a37143717031 3 7 (62869152204140) box27686_30_gram1522 box27686_30_gram1523
private theorem box27686_30_gram1521_checked : box27686_30_gram1521.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1519_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1521_run box27686_30_gram1521_left_eq box27686_30_gram1521_right_eq box27686_30_gram1522_checked box27686_30_gram1523_checked

def box27686_30_gram1519 : Tree 12 := .split 8 0x9840849398308473807387a187a3a371 1 7 (-62734214503372) box27686_30_gram1520 box27686_30_gram1521
private theorem box27686_30_gram1519_checked : box27686_30_gram1519.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1518_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1519_run box27686_30_gram1519_left_eq box27686_30_gram1519_right_eq box27686_30_gram1520_checked box27686_30_gram1521_checked

private theorem box27686_30_gram1524_run : box27686_30_gram1518_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1518_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1518_right

private def box27686_30_gram1524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1518_right 0 0 1 7 (-62734214503372) false).map Grid.toRows)
private def box27686_30_gram1524_left : Option (Grid 12) := box27686_30_gram1524_leftRows.map Grid.ofRows
private theorem box27686_30_gram1524_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1518_right 0 0 1 7 (-62734214503372) false = box27686_30_gram1524_left := by decide +kernel

private def box27686_30_gram1524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1518_right 0 0 1 7 (-62734214503372) true).map Grid.toRows)
private def box27686_30_gram1524_right : Option (Grid 12) := box27686_30_gram1524_rightRows.map Grid.ofRows
private theorem box27686_30_gram1524_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1518_right 0 0 1 7 (-62734214503372) true = box27686_30_gram1524_right := by decide +kernel

private def box27686_30_gram1525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1524_left.bind (run row27686Orientation.signs 32 0xb597b1848193b27382739173b781957184718741973184909840b398b198b18491749783807387a1b7938193b18391738471874190319840b39891749783807387a184a1903198408193917380738471874198409174978387a181939173847191749783217387a18193705150313270984084938471534184a09840849380734031984084a787a380a3a0739143504375a154a1a471a37143717031))).map Grid.toRows)
private def box27686_30_gram1525_run0 : Option (Grid 12) := box27686_30_gram1525_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1525_run0_eq : (box27686_30_gram1524_left.bind (run row27686Orientation.signs 32 0xb597b1848193b27382739173b781957184718741973184909840b398b198b18491749783807387a1b7938193b18391738471874190319840b39891749783807387a184a1903198408193917380738471874198409174978387a181939173847191749783217387a18193705150313270984084938471534184a09840849380734031984084a787a380a3a0739143504375a154a1a471a37143717031)) = box27686_30_gram1525_run0 := by decide +kernel

private def box27686_30_gram1525_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1525_run0.bind (run row27686Orientation.signs 32 0xb597b1848193b27382739173b781957184718741973184909840b398b198b18491749783807387a1b7938193b18391738471874190319840b39891749783807387a184a1903198408193917380738471874198409174978387a18193))).map Grid.toRows)
private def box27686_30_gram1525_run32 : Option (Grid 12) := box27686_30_gram1525_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1525_run32_eq : (box27686_30_gram1525_run0.bind (run row27686Orientation.signs 32 0xb597b1848193b27382739173b781957184718741973184909840b398b198b18491749783807387a1b7938193b18391738471874190319840b39891749783807387a184a1903198408193917380738471874198409174978387a18193)) = box27686_30_gram1525_run32 := by decide +kernel

private def box27686_30_gram1525_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1525_run32.bind (run row27686Orientation.signs 14 0xb597b1848193b27382739173b781957184718741973184909840b398))).map Grid.toRows)
private def box27686_30_gram1525_run64 : Option (Grid 12) := box27686_30_gram1525_run64Rows.map Grid.ofRows
private theorem box27686_30_gram1525_run64_eq : (box27686_30_gram1525_run32.bind (run row27686Orientation.signs 14 0xb597b1848193b27382739173b781957184718741973184909840b398)) = box27686_30_gram1525_run64 := by decide +kernel

private theorem box27686_30_gram1525_run : box27686_30_gram1524_left.bind (run row27686Orientation.signs 78 0xb597b1848193b27382739173b781957184718741973184909840b398b198b18491749783807387a1b7938193b18391738471874190319840b39891749783807387a184a1903198408193917380738471874198409174978387a181939173847191749783217387a18193705150313270984084938471534184a09840849380734031984084a787a380a3a0739143504375a154a1a471a37143717031) = box27686_30_gram1525_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0xb597b1848193b27382739173b781957184718741973184909840b398b198b18491749783807387a1b7938193b18391738471874190319840b39891749783807387a184a1903198408193917380738471874198409174978387a181939173847191749783217387a18193705150313270984084938471534184a09840849380734031984084a787a380a3a0739143504375a154a1a471a37143717031 box27686_30_gram1525_run0_eq (run_from_eq row27686Orientation.signs 32 14 0xb597b1848193b27382739173b781957184718741973184909840b398b198b18491749783807387a1b7938193b18391738471874190319840b39891749783807387a184a1903198408193917380738471874198409174978387a18193 box27686_30_gram1525_run32_eq (box27686_30_gram1525_run64_eq))

private def box27686_30_gram1525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1525_run64 0 0 3 7 (62869152204140) false).map Grid.toRows)
private def box27686_30_gram1525_left : Option (Grid 12) := box27686_30_gram1525_leftRows.map Grid.ofRows
private theorem box27686_30_gram1525_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1525_run64 0 0 3 7 (62869152204140) false = box27686_30_gram1525_left := by decide +kernel

private def box27686_30_gram1525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1525_run64 0 0 3 7 (62869152204140) true).map Grid.toRows)
private def box27686_30_gram1525_right : Option (Grid 12) := box27686_30_gram1525_rightRows.map Grid.ofRows
private theorem box27686_30_gram1525_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1525_run64 0 0 3 7 (62869152204140) true = box27686_30_gram1525_right := by decide +kernel

private def box27686_30_gram1526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1525_left.bind (run row27686Orientation.signs 4 0x52b65273b2815371))).map Grid.toRows)
private def box27686_30_gram1526_run0 : Option (Grid 12) := box27686_30_gram1526_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1526_run0_eq : (box27686_30_gram1525_left.bind (run row27686Orientation.signs 4 0x52b65273b2815371)) = box27686_30_gram1526_run0 := by decide +kernel

private theorem box27686_30_gram1526_run : box27686_30_gram1525_left.bind (run row27686Orientation.signs 4 0x52b65273b2815371) = box27686_30_gram1526_run0 :=
  box27686_30_gram1526_run0_eq

def box27686_30_gram1526 : Tree 12 := .close 4 0x52b65273b2815371
private theorem box27686_30_gram1526_checked : box27686_30_gram1526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1525_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1526_run (by decide +kernel)

private def box27686_30_gram1527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1525_right.bind (run row27686Orientation.signs 4 0x52b65273b2815371))).map Grid.toRows)
private def box27686_30_gram1527_run0 : Option (Grid 12) := box27686_30_gram1527_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1527_run0_eq : (box27686_30_gram1525_right.bind (run row27686Orientation.signs 4 0x52b65273b2815371)) = box27686_30_gram1527_run0 := by decide +kernel

private theorem box27686_30_gram1527_run : box27686_30_gram1525_right.bind (run row27686Orientation.signs 4 0x52b65273b2815371) = box27686_30_gram1527_run0 :=
  box27686_30_gram1527_run0_eq

def box27686_30_gram1527 : Tree 12 := .close 4 0x52b65273b2815371
private theorem box27686_30_gram1527_checked : box27686_30_gram1527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1525_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1527_run (by decide +kernel)

def box27686_30_gram1525 : Tree 12 := .split 78 0xb597b1848193b27382739173b781957184718741973184909840b398b198b18491749783807387a1b7938193b18391738471874190319840b39891749783807387a184a1903198408193917380738471874198409174978387a181939173847191749783217387a18193705150313270984084938471534184a09840849380734031984084a787a380a3a0739143504375a154a1a471a37143717031 3 7 (62869152204140) box27686_30_gram1526 box27686_30_gram1527
private theorem box27686_30_gram1525_checked : box27686_30_gram1525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1524_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1525_run box27686_30_gram1525_left_eq box27686_30_gram1525_right_eq box27686_30_gram1526_checked box27686_30_gram1527_checked

private def box27686_30_gram1528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1524_right.bind (run row27686Orientation.signs 16 0x6372534198408073765363725471327084a787a387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_30_gram1528_run0 : Option (Grid 12) := box27686_30_gram1528_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1528_run0_eq : (box27686_30_gram1524_right.bind (run row27686Orientation.signs 16 0x6372534198408073765363725471327084a787a387a175a1a471a37143717031)) = box27686_30_gram1528_run0 := by decide +kernel

private theorem box27686_30_gram1528_run : box27686_30_gram1524_right.bind (run row27686Orientation.signs 16 0x6372534198408073765363725471327084a787a387a175a1a471a37143717031) = box27686_30_gram1528_run0 :=
  box27686_30_gram1528_run0_eq

private def box27686_30_gram1528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1528_run0 0 0 3 7 (62869152204140) false).map Grid.toRows)
private def box27686_30_gram1528_left : Option (Grid 12) := box27686_30_gram1528_leftRows.map Grid.ofRows
private theorem box27686_30_gram1528_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1528_run0 0 0 3 7 (62869152204140) false = box27686_30_gram1528_left := by decide +kernel

private def box27686_30_gram1528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1528_run0 0 0 3 7 (62869152204140) true).map Grid.toRows)
private def box27686_30_gram1528_right : Option (Grid 12) := box27686_30_gram1528_rightRows.map Grid.ofRows
private theorem box27686_30_gram1528_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1528_run0 0 0 3 7 (62869152204140) true = box27686_30_gram1528_right := by decide +kernel

private def box27686_30_gram1529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1528_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696718621762186b996b86175967186217621984061758471762161a5978387a1a62161a5819382738073a6537653635298a3a273527321739843904384719731403184a03270a940984087a38493a9838173a07380739143a371537143717031))).map Grid.toRows)
private def box27686_30_gram1529_run0 : Option (Grid 12) := box27686_30_gram1529_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1529_run0_eq : (box27686_30_gram1528_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696718621762186b996b86175967186217621984061758471762161a5978387a1a62161a5819382738073a6537653635298a3a273527321739843904384719731403184a03270a940984087a38493a9838173a07380739143a371537143717031)) = box27686_30_gram1529_run0 := by decide +kernel

private def box27686_30_gram1529_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1529_run0.bind (run row27686Orientation.signs 20 0x63b996b8b39898b696718621762186b996b86175967186217621984061758471762161a5978387a1))).map Grid.toRows)
private def box27686_30_gram1529_run32 : Option (Grid 12) := box27686_30_gram1529_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1529_run32_eq : (box27686_30_gram1529_run0.bind (run row27686Orientation.signs 20 0x63b996b8b39898b696718621762186b996b86175967186217621984061758471762161a5978387a1)) = box27686_30_gram1529_run32 := by decide +kernel

private theorem box27686_30_gram1529_run : box27686_30_gram1528_left.bind (run row27686Orientation.signs 52 0x63b996b8b39898b696718621762186b996b86175967186217621984061758471762161a5978387a1a62161a5819382738073a6537653635298a3a273527321739843904384719731403184a03270a940984087a38493a9838173a07380739143a371537143717031) = box27686_30_gram1529_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x63b996b8b39898b696718621762186b996b86175967186217621984061758471762161a5978387a1a62161a5819382738073a6537653635298a3a273527321739843904384719731403184a03270a940984087a38493a9838173a07380739143a371537143717031 box27686_30_gram1529_run0_eq (box27686_30_gram1529_run32_eq)

def box27686_30_gram1529 : Tree 12 := .close 52 0x63b996b8b39898b696718621762186b996b86175967186217621984061758471762161a5978387a1a62161a5819382738073a6537653635298a3a273527321739843904384719731403184a03270a940984087a38493a9838173a07380739143a371537143717031
private theorem box27686_30_gram1529_checked : box27686_30_gram1529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1528_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1529_run (by decide +kernel)

private def box27686_30_gram1530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1528_right.bind (run row27686Orientation.signs 22 0x6352819352732173984390438471403184a03270984087a384938173a07380739143a3716371537143717031))).map Grid.toRows)
private def box27686_30_gram1530_run0 : Option (Grid 12) := box27686_30_gram1530_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1530_run0_eq : (box27686_30_gram1528_right.bind (run row27686Orientation.signs 22 0x6352819352732173984390438471403184a03270984087a384938173a07380739143a3716371537143717031)) = box27686_30_gram1530_run0 := by decide +kernel

private theorem box27686_30_gram1530_run : box27686_30_gram1528_right.bind (run row27686Orientation.signs 22 0x6352819352732173984390438471403184a03270984087a384938173a07380739143a3716371537143717031) = box27686_30_gram1530_run0 :=
  box27686_30_gram1530_run0_eq

private def box27686_30_gram1530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1530_run0 0 0 1 10 (114081575582837) false).map Grid.toRows)
private def box27686_30_gram1530_left : Option (Grid 12) := box27686_30_gram1530_leftRows.map Grid.ofRows
private theorem box27686_30_gram1530_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1530_run0 0 0 1 10 (114081575582837) false = box27686_30_gram1530_left := by decide +kernel

private def box27686_30_gram1530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1530_run0 0 0 1 10 (114081575582837) true).map Grid.toRows)
private def box27686_30_gram1530_right : Option (Grid 12) := box27686_30_gram1530_rightRows.map Grid.ofRows
private theorem box27686_30_gram1530_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1530_run0 0 0 1 10 (114081575582837) true = box27686_30_gram1530_right := by decide +kernel

private def box27686_30_gram1531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1530_left.bind (run row27686Orientation.signs 32 0x409898b6807384a196718621762186b996b8617598a396a3819391736352973186217621a94061a5a6759174978382735273a073a653765387a175a1a471a371))).map Grid.toRows)
private def box27686_30_gram1531_run0 : Option (Grid 12) := box27686_30_gram1531_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1531_run0_eq : (box27686_30_gram1530_left.bind (run row27686Orientation.signs 32 0x409898b6807384a196718621762186b996b8617598a396a3819391736352973186217621a94061a5a6759174978382735273a073a653765387a175a1a471a371)) = box27686_30_gram1531_run0 := by decide +kernel

private theorem box27686_30_gram1531_run : box27686_30_gram1530_left.bind (run row27686Orientation.signs 32 0x409898b6807384a196718621762186b996b8617598a396a3819391736352973186217621a94061a5a6759174978382735273a073a653765387a175a1a471a371) = box27686_30_gram1531_run0 :=
  box27686_30_gram1531_run0_eq

def box27686_30_gram1531 : Tree 12 := .close 32 0x409898b6807384a196718621762186b996b8617598a396a3819391736352973186217621a94061a5a6759174978382735273a073a653765387a175a1a471a371
private theorem box27686_30_gram1531_checked : box27686_30_gram1531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1530_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1531_run (by decide +kernel)

private def box27686_30_gram1532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1530_right.bind (run row27686Orientation.signs 32 0x85628261862186b996b8617598a38273527387a185a19671973186217621a94086b996b861a598a396a381938573a653914390436352537140318621a94043a761a5a675a983978382735273a073a653765387a175a1a471a371))).map Grid.toRows)
private def box27686_30_gram1532_run0 : Option (Grid 12) := box27686_30_gram1532_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1532_run0_eq : (box27686_30_gram1530_right.bind (run row27686Orientation.signs 32 0x85628261862186b996b8617598a38273527387a185a19671973186217621a94086b996b861a598a396a381938573a653914390436352537140318621a94043a761a5a675a983978382735273a073a653765387a175a1a471a371)) = box27686_30_gram1532_run0 := by decide +kernel

private def box27686_30_gram1532_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1532_run0.bind (run row27686Orientation.signs 13 0x85628261862186b996b8617598a38273527387a185a196719731))).map Grid.toRows)
private def box27686_30_gram1532_run32 : Option (Grid 12) := box27686_30_gram1532_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1532_run32_eq : (box27686_30_gram1532_run0.bind (run row27686Orientation.signs 13 0x85628261862186b996b8617598a38273527387a185a196719731)) = box27686_30_gram1532_run32 := by decide +kernel

private theorem box27686_30_gram1532_run : box27686_30_gram1530_right.bind (run row27686Orientation.signs 45 0x85628261862186b996b8617598a38273527387a185a19671973186217621a94086b996b861a598a396a381938573a653914390436352537140318621a94043a761a5a675a983978382735273a073a653765387a175a1a471a371) = box27686_30_gram1532_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x85628261862186b996b8617598a38273527387a185a19671973186217621a94086b996b861a598a396a381938573a653914390436352537140318621a94043a761a5a675a983978382735273a073a653765387a175a1a471a371 box27686_30_gram1532_run0_eq (box27686_30_gram1532_run32_eq)

def box27686_30_gram1532 : Tree 12 := .close 45 0x85628261862186b996b8617598a38273527387a185a19671973186217621a94086b996b861a598a396a381938573a653914390436352537140318621a94043a761a5a675a983978382735273a073a653765387a175a1a471a371
private theorem box27686_30_gram1532_checked : box27686_30_gram1532.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1530_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1532_run (by decide +kernel)

def box27686_30_gram1530 : Tree 12 := .split 22 0x6352819352732173984390438471403184a03270984087a384938173a07380739143a3716371537143717031 1 10 (114081575582837) box27686_30_gram1531 box27686_30_gram1532
private theorem box27686_30_gram1530_checked : box27686_30_gram1530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1528_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1530_run box27686_30_gram1530_left_eq box27686_30_gram1530_right_eq box27686_30_gram1531_checked box27686_30_gram1532_checked

def box27686_30_gram1528 : Tree 12 := .split 16 0x6372534198408073765363725471327084a787a387a175a1a471a37143717031 3 7 (62869152204140) box27686_30_gram1529 box27686_30_gram1530
private theorem box27686_30_gram1528_checked : box27686_30_gram1528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1524_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1528_run box27686_30_gram1528_left_eq box27686_30_gram1528_right_eq box27686_30_gram1529_checked box27686_30_gram1530_checked

def box27686_30_gram1524 : Tree 12 := .split 0 0x0 1 7 (-62734214503372) box27686_30_gram1525 box27686_30_gram1528
private theorem box27686_30_gram1524_checked : box27686_30_gram1524.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1518_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1524_run box27686_30_gram1524_left_eq box27686_30_gram1524_right_eq box27686_30_gram1525_checked box27686_30_gram1528_checked

def box27686_30_gram1518 : Tree 12 := .split 5 0x92304031327043717031 1 10 (108467895340888) box27686_30_gram1519 box27686_30_gram1524
theorem box27686_30_gram1518_checked : box27686_30_gram1518.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1504_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1518_run box27686_30_gram1518_left_eq box27686_30_gram1518_right_eq box27686_30_gram1519_checked box27686_30_gram1524_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
