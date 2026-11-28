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
private def box27686_30_gram1869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1868_left.bind (run row27686Orientation.signs 8 0x403192304371327043a75073a3717031))).map Grid.toRows)
private def box27686_30_gram1869_run0 : Option (Grid 12) := box27686_30_gram1869_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1869_run0_eq : (box27686_30_gram1868_left.bind (run row27686Orientation.signs 8 0x403192304371327043a75073a3717031)) = box27686_30_gram1869_run0 := by decide +kernel

private theorem box27686_30_gram1869_run : box27686_30_gram1868_left.bind (run row27686Orientation.signs 8 0x403192304371327043a75073a3717031) = box27686_30_gram1869_run0 :=
  box27686_30_gram1869_run0_eq

private def box27686_30_gram1869_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1869_run0 0 0 1 10 (108467895340888) false).map Grid.toRows)
private def box27686_30_gram1869_left : Option (Grid 12) := box27686_30_gram1869_leftRows.map Grid.ofRows
private theorem box27686_30_gram1869_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1869_run0 0 0 1 10 (108467895340888) false = box27686_30_gram1869_left := by decide +kernel

private def box27686_30_gram1869_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1869_run0 0 0 1 10 (108467895340888) true).map Grid.toRows)
private def box27686_30_gram1869_right : Option (Grid 12) := box27686_30_gram1869_rightRows.map Grid.ofRows
private theorem box27686_30_gram1869_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1869_run0 0 0 1 10 (108467895340888) true = box27686_30_gram1869_right := by decide +kernel

private def box27686_30_gram1870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1869_left.bind (run row27686Orientation.signs 14 0x984084a08490983084a7807387a1847187a3a07387a1a471a371a051))).map Grid.toRows)
private def box27686_30_gram1870_run0 : Option (Grid 12) := box27686_30_gram1870_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1870_run0_eq : (box27686_30_gram1869_left.bind (run row27686Orientation.signs 14 0x984084a08490983084a7807387a1847187a3a07387a1a471a371a051)) = box27686_30_gram1870_run0 := by decide +kernel

private theorem box27686_30_gram1870_run : box27686_30_gram1869_left.bind (run row27686Orientation.signs 14 0x984084a08490983084a7807387a1847187a3a07387a1a471a371a051) = box27686_30_gram1870_run0 :=
  box27686_30_gram1870_run0_eq

private def box27686_30_gram1870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1870_run0 0 0 1 7 (-62734214503372) false).map Grid.toRows)
private def box27686_30_gram1870_left : Option (Grid 12) := box27686_30_gram1870_leftRows.map Grid.ofRows
private theorem box27686_30_gram1870_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1870_run0 0 0 1 7 (-62734214503372) false = box27686_30_gram1870_left := by decide +kernel

private def box27686_30_gram1870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1870_run0 0 0 1 7 (-62734214503372) true).map Grid.toRows)
private def box27686_30_gram1870_right : Option (Grid 12) := box27686_30_gram1870_rightRows.map Grid.ofRows
private theorem box27686_30_gram1870_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1870_run0 0 0 1 7 (-62734214503372) true = box27686_30_gram1870_right := by decide +kernel

private def box27686_30_gram1871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1870_left.bind (run row27686Orientation.signs 31 0x7193978387a19174819397839173817387a19840917481939783917387a1847198409174849381939783807387a1984084a78193914387a1a47143717031))).map Grid.toRows)
private def box27686_30_gram1871_run0 : Option (Grid 12) := box27686_30_gram1871_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1871_run0_eq : (box27686_30_gram1870_left.bind (run row27686Orientation.signs 31 0x7193978387a19174819397839173817387a19840917481939783917387a1847198409174849381939783807387a1984084a78193914387a1a47143717031)) = box27686_30_gram1871_run0 := by decide +kernel

private theorem box27686_30_gram1871_run : box27686_30_gram1870_left.bind (run row27686Orientation.signs 31 0x7193978387a19174819397839173817387a19840917481939783917387a1847198409174849381939783807387a1984084a78193914387a1a47143717031) = box27686_30_gram1871_run0 :=
  box27686_30_gram1871_run0_eq

def box27686_30_gram1871 : Tree 12 := .close 31 0x7193978387a19174819397839173817387a19840917481939783917387a1847198409174849381939783807387a1984084a78193914387a1a47143717031
private theorem box27686_30_gram1871_checked : box27686_30_gram1871.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1870_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1871_run (by decide +kernel)

private def box27686_30_gram1872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1870_right.bind (run row27686Orientation.signs 32 0xb398b198b597b297b18481939173b781957184719731903192a084909840b198b18491749783807387a1873190318490a9409840819391738471903191749783807387a1b19781939173b781a08197319174b7939783b183807387a1b398b18481939173984091749783807387a184a181939173984091749783807387a184938193a983a273534140313270984084a7914387a175a154a1a471a37143717031))).map Grid.toRows)
private def box27686_30_gram1872_run0 : Option (Grid 12) := box27686_30_gram1872_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1872_run0_eq : (box27686_30_gram1870_right.bind (run row27686Orientation.signs 32 0xb398b198b597b297b18481939173b781957184719731903192a084909840b198b18491749783807387a1873190318490a9409840819391738471903191749783807387a1b19781939173b781a08197319174b7939783b183807387a1b398b18481939173984091749783807387a184a181939173984091749783807387a184938193a983a273534140313270984084a7914387a175a154a1a471a37143717031)) = box27686_30_gram1872_run0 := by decide +kernel

private def box27686_30_gram1872_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1872_run0.bind (run row27686Orientation.signs 32 0xb398b198b597b297b18481939173b781957184719731903192a084909840b198b18491749783807387a1873190318490a9409840819391738471903191749783807387a1b19781939173b781a08197319174b7939783b183807387a1b398b184))).map Grid.toRows)
private def box27686_30_gram1872_run32 : Option (Grid 12) := box27686_30_gram1872_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1872_run32_eq : (box27686_30_gram1872_run0.bind (run row27686Orientation.signs 32 0xb398b198b597b297b18481939173b781957184719731903192a084909840b198b18491749783807387a1873190318490a9409840819391738471903191749783807387a1b19781939173b781a08197319174b7939783b183807387a1b398b184)) = box27686_30_gram1872_run32 := by decide +kernel

private def box27686_30_gram1872_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1872_run32.bind (run row27686Orientation.signs 16 0xb398b198b597b297b18481939173b781957184719731903192a084909840b198))).map Grid.toRows)
private def box27686_30_gram1872_run64 : Option (Grid 12) := box27686_30_gram1872_run64Rows.map Grid.ofRows
private theorem box27686_30_gram1872_run64_eq : (box27686_30_gram1872_run32.bind (run row27686Orientation.signs 16 0xb398b198b597b297b18481939173b781957184719731903192a084909840b198)) = box27686_30_gram1872_run64 := by decide +kernel

private theorem box27686_30_gram1872_run : box27686_30_gram1870_right.bind (run row27686Orientation.signs 80 0xb398b198b597b297b18481939173b781957184719731903192a084909840b198b18491749783807387a1873190318490a9409840819391738471903191749783807387a1b19781939173b781a08197319174b7939783b183807387a1b398b18481939173984091749783807387a184a181939173984091749783807387a184938193a983a273534140313270984084a7914387a175a154a1a471a37143717031) = box27686_30_gram1872_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0xb398b198b597b297b18481939173b781957184719731903192a084909840b198b18491749783807387a1873190318490a9409840819391738471903191749783807387a1b19781939173b781a08197319174b7939783b183807387a1b398b18481939173984091749783807387a184a181939173984091749783807387a184938193a983a273534140313270984084a7914387a175a154a1a471a37143717031 box27686_30_gram1872_run0_eq (run_from_eq row27686Orientation.signs 32 16 0xb398b198b597b297b18481939173b781957184719731903192a084909840b198b18491749783807387a1873190318490a9409840819391738471903191749783807387a1b19781939173b781a08197319174b7939783b183807387a1b398b184 box27686_30_gram1872_run32_eq (box27686_30_gram1872_run64_eq))

private def box27686_30_gram1872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1872_run64 0 0 3 7 (74600751203487) false).map Grid.toRows)
private def box27686_30_gram1872_left : Option (Grid 12) := box27686_30_gram1872_leftRows.map Grid.ofRows
private theorem box27686_30_gram1872_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1872_run64 0 0 3 7 (74600751203487) false = box27686_30_gram1872_left := by decide +kernel

private def box27686_30_gram1872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1872_run64 0 0 3 7 (74600751203487) true).map Grid.toRows)
private def box27686_30_gram1872_right : Option (Grid 12) := box27686_30_gram1872_rightRows.map Grid.ofRows
private theorem box27686_30_gram1872_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1872_run64 0 0 3 7 (74600751203487) true = box27686_30_gram1872_right := by decide +kernel

private def box27686_30_gram1873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1872_left.bind (run row27686Orientation.signs 32 0x21b8b1a5ba85b2658193827352739173b562ba81b28185713270b198b597b265b1849174819397838573b2738273527391738173217387a1b7819571537187317031849032709840))).map Grid.toRows)
private def box27686_30_gram1873_run0 : Option (Grid 12) := box27686_30_gram1873_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1873_run0_eq : (box27686_30_gram1872_left.bind (run row27686Orientation.signs 32 0x21b8b1a5ba85b2658193827352739173b562ba81b28185713270b198b597b265b1849174819397838573b2738273527391738173217387a1b7819571537187317031849032709840)) = box27686_30_gram1873_run0 := by decide +kernel

private def box27686_30_gram1873_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1873_run0.bind (run row27686Orientation.signs 4 0x21b8b1a5ba85b265))).map Grid.toRows)
private def box27686_30_gram1873_run32 : Option (Grid 12) := box27686_30_gram1873_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1873_run32_eq : (box27686_30_gram1873_run0.bind (run row27686Orientation.signs 4 0x21b8b1a5ba85b265)) = box27686_30_gram1873_run32 := by decide +kernel

private theorem box27686_30_gram1873_run : box27686_30_gram1872_left.bind (run row27686Orientation.signs 36 0x21b8b1a5ba85b2658193827352739173b562ba81b28185713270b198b597b265b1849174819397838573b2738273527391738173217387a1b7819571537187317031849032709840) = box27686_30_gram1873_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x21b8b1a5ba85b2658193827352739173b562ba81b28185713270b198b597b265b1849174819397838573b2738273527391738173217387a1b7819571537187317031849032709840 box27686_30_gram1873_run0_eq (box27686_30_gram1873_run32_eq)

def box27686_30_gram1873 : Tree 12 := .close 36 0x21b8b1a5ba85b2658193827352739173b562ba81b28185713270b198b597b265b1849174819397838573b2738273527391738173217387a1b7819571537187317031849032709840
private theorem box27686_30_gram1873_checked : box27686_30_gram1873.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1872_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1873_run (by decide +kernel)

private def box27686_30_gram1874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1872_right.bind (run row27686Orientation.signs 15 0x52b6b281b198b597b29797839873827352738173217387a1b78197318731))).map Grid.toRows)
private def box27686_30_gram1874_run0 : Option (Grid 12) := box27686_30_gram1874_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1874_run0_eq : (box27686_30_gram1872_right.bind (run row27686Orientation.signs 15 0x52b6b281b198b597b29797839873827352738173217387a1b78197318731)) = box27686_30_gram1874_run0 := by decide +kernel

private theorem box27686_30_gram1874_run : box27686_30_gram1872_right.bind (run row27686Orientation.signs 15 0x52b6b281b198b597b29797839873827352738173217387a1b78197318731) = box27686_30_gram1874_run0 :=
  box27686_30_gram1874_run0_eq

def box27686_30_gram1874 : Tree 12 := .close 15 0x52b6b281b198b597b29797839873827352738173217387a1b78197318731
private theorem box27686_30_gram1874_checked : box27686_30_gram1874.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1872_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1874_run (by decide +kernel)

def box27686_30_gram1872 : Tree 12 := .split 80 0xb398b198b597b297b18481939173b781957184719731903192a084909840b198b18491749783807387a1873190318490a9409840819391738471903191749783807387a1b19781939173b781a08197319174b7939783b183807387a1b398b18481939173984091749783807387a184a181939173984091749783807387a184938193a983a273534140313270984084a7914387a175a154a1a471a37143717031 3 7 (74600751203487) box27686_30_gram1873 box27686_30_gram1874
private theorem box27686_30_gram1872_checked : box27686_30_gram1872.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1870_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1872_run box27686_30_gram1872_left_eq box27686_30_gram1872_right_eq box27686_30_gram1873_checked box27686_30_gram1874_checked

def box27686_30_gram1870 : Tree 12 := .split 14 0x984084a08490983084a7807387a1847187a3a07387a1a471a371a051 1 7 (-62734214503372) box27686_30_gram1871 box27686_30_gram1872
private theorem box27686_30_gram1870_checked : box27686_30_gram1870.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1869_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1870_run box27686_30_gram1870_left_eq box27686_30_gram1870_right_eq box27686_30_gram1871_checked box27686_30_gram1872_checked

private def box27686_30_gram1875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1869_right.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_30_gram1875_run0 : Option (Grid 12) := box27686_30_gram1875_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1875_run0_eq : (box27686_30_gram1869_right.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_30_gram1875_run0 := by decide +kernel

private theorem box27686_30_gram1875_run : box27686_30_gram1869_right.bind (run row27686Orientation.signs 1 0x87a1) = box27686_30_gram1875_run0 :=
  box27686_30_gram1875_run0_eq

private def box27686_30_gram1875_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1875_run0 0 0 1 7 (-62734214503372) false).map Grid.toRows)
private def box27686_30_gram1875_left : Option (Grid 12) := box27686_30_gram1875_leftRows.map Grid.ofRows
private theorem box27686_30_gram1875_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1875_run0 0 0 1 7 (-62734214503372) false = box27686_30_gram1875_left := by decide +kernel

private def box27686_30_gram1875_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1875_run0 0 0 1 7 (-62734214503372) true).map Grid.toRows)
private def box27686_30_gram1875_right : Option (Grid 12) := box27686_30_gram1875_rightRows.map Grid.ofRows
private theorem box27686_30_gram1875_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1875_run0 0 0 1 7 (-62734214503372) true = box27686_30_gram1875_right := by decide +kernel

private def box27686_30_gram1876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1875_left.bind (run row27686Orientation.signs 32 0x52b6b28182718731b198b597b1849174819397838273917387a1b781957184718741973184909840b198b1849174819397839173807387a1847187319031849098409174b79381939783b1839173807387a184719031b398917481939783917387a198409174819397839173807387a1917481939783917387a184a19174819397839173874191749783984387a184a184718493819384a098408493527321738073537140313270984084a787a380a3a073914375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_30_gram1876_run0 : Option (Grid 12) := box27686_30_gram1876_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1876_run0_eq : (box27686_30_gram1875_left.bind (run row27686Orientation.signs 32 0x52b6b28182718731b198b597b1849174819397838273917387a1b781957184718741973184909840b198b1849174819397839173807387a1847187319031849098409174b79381939783b1839173807387a184719031b398917481939783917387a198409174819397839173807387a1917481939783917387a184a19174819397839173874191749783984387a184a184718493819384a098408493527321738073537140313270984084a787a380a3a073914375a1a4718471a37143717031)) = box27686_30_gram1876_run0 := by decide +kernel

private def box27686_30_gram1876_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1876_run0.bind (run row27686Orientation.signs 32 0x52b6b28182718731b198b597b1849174819397838273917387a1b781957184718741973184909840b198b1849174819397839173807387a1847187319031849098409174b79381939783b1839173807387a184719031b398917481939783917387a198409174819397839173807387a1917481939783917387a184a191748193))).map Grid.toRows)
private def box27686_30_gram1876_run32 : Option (Grid 12) := box27686_30_gram1876_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1876_run32_eq : (box27686_30_gram1876_run0.bind (run row27686Orientation.signs 32 0x52b6b28182718731b198b597b1849174819397838273917387a1b781957184718741973184909840b198b1849174819397839173807387a1847187319031849098409174b79381939783b1839173807387a184719031b398917481939783917387a198409174819397839173807387a1917481939783917387a184a191748193)) = box27686_30_gram1876_run32 := by decide +kernel

private def box27686_30_gram1876_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1876_run32.bind (run row27686Orientation.signs 32 0x52b6b28182718731b198b597b1849174819397838273917387a1b781957184718741973184909840b198b1849174819397839173807387a18471873190318490))).map Grid.toRows)
private def box27686_30_gram1876_run64 : Option (Grid 12) := box27686_30_gram1876_run64Rows.map Grid.ofRows
private theorem box27686_30_gram1876_run64_eq : (box27686_30_gram1876_run32.bind (run row27686Orientation.signs 32 0x52b6b28182718731b198b597b1849174819397838273917387a1b781957184718741973184909840b198b1849174819397839173807387a18471873190318490)) = box27686_30_gram1876_run64 := by decide +kernel

private theorem box27686_30_gram1876_run : box27686_30_gram1875_left.bind (run row27686Orientation.signs 96 0x52b6b28182718731b198b597b1849174819397838273917387a1b781957184718741973184909840b198b1849174819397839173807387a1847187319031849098409174b79381939783b1839173807387a184719031b398917481939783917387a198409174819397839173807387a1917481939783917387a184a19174819397839173874191749783984387a184a184718493819384a098408493527321738073537140313270984084a787a380a3a073914375a1a4718471a37143717031) = box27686_30_gram1876_run64 :=
  run_from_eq row27686Orientation.signs 32 64 0x52b6b28182718731b198b597b1849174819397838273917387a1b781957184718741973184909840b198b1849174819397839173807387a1847187319031849098409174b79381939783b1839173807387a184719031b398917481939783917387a198409174819397839173807387a1917481939783917387a184a19174819397839173874191749783984387a184a184718493819384a098408493527321738073537140313270984084a787a380a3a073914375a1a4718471a37143717031 box27686_30_gram1876_run0_eq (run_from_eq row27686Orientation.signs 32 32 0x52b6b28182718731b198b597b1849174819397838273917387a1b781957184718741973184909840b198b1849174819397839173807387a1847187319031849098409174b79381939783b1839173807387a184719031b398917481939783917387a198409174819397839173807387a1917481939783917387a184a191748193 box27686_30_gram1876_run32_eq (box27686_30_gram1876_run64_eq))

def box27686_30_gram1876 : Tree 12 := .close 96 0x52b6b28182718731b198b597b1849174819397838273917387a1b781957184718741973184909840b198b1849174819397839173807387a1847187319031849098409174b79381939783b1839173807387a184719031b398917481939783917387a198409174819397839173807387a1917481939783917387a184a19174819397839173874191749783984387a184a184718493819384a098408493527321738073537140313270984084a787a380a3a073914375a1a4718471a37143717031
private theorem box27686_30_gram1876_checked : box27686_30_gram1876.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1875_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1876_run (by decide +kernel)

private def box27686_30_gram1877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1875_right.bind (run row27686Orientation.signs 21 0x984084a7807387a181939840849380734031984084a787a380a3a073914387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_30_gram1877_run0 : Option (Grid 12) := box27686_30_gram1877_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1877_run0_eq : (box27686_30_gram1875_right.bind (run row27686Orientation.signs 21 0x984084a7807387a181939840849380734031984084a787a380a3a073914387a175a1a471a37143717031)) = box27686_30_gram1877_run0 := by decide +kernel

private theorem box27686_30_gram1877_run : box27686_30_gram1875_right.bind (run row27686Orientation.signs 21 0x984084a7807387a181939840849380734031984084a787a380a3a073914387a175a1a471a37143717031) = box27686_30_gram1877_run0 :=
  box27686_30_gram1877_run0_eq

private def box27686_30_gram1877_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1877_run0 0 0 3 7 (74600751203487) false).map Grid.toRows)
private def box27686_30_gram1877_left : Option (Grid 12) := box27686_30_gram1877_leftRows.map Grid.ofRows
private theorem box27686_30_gram1877_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1877_run0 0 0 3 7 (74600751203487) false = box27686_30_gram1877_left := by decide +kernel

private def box27686_30_gram1877_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1877_run0 0 0 3 7 (74600751203487) true).map Grid.toRows)
private def box27686_30_gram1877_right : Option (Grid 12) := box27686_30_gram1877_rightRows.map Grid.ofRows
private theorem box27686_30_gram1877_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1877_run0 0 0 3 7 (74600751203487) true = box27686_30_gram1877_right := by decide +kernel

private def box27686_30_gram1878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1877_left.bind (run row27686Orientation.signs 9 0x217332708193914363725371437170313270))).map Grid.toRows)
private def box27686_30_gram1878_run0 : Option (Grid 12) := box27686_30_gram1878_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1878_run0_eq : (box27686_30_gram1877_left.bind (run row27686Orientation.signs 9 0x217332708193914363725371437170313270)) = box27686_30_gram1878_run0 := by decide +kernel

private theorem box27686_30_gram1878_run : box27686_30_gram1877_left.bind (run row27686Orientation.signs 9 0x217332708193914363725371437170313270) = box27686_30_gram1878_run0 :=
  box27686_30_gram1878_run0_eq

private def box27686_30_gram1878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1878_run0 0 0 1 10 (114081575582837) false).map Grid.toRows)
private def box27686_30_gram1878_left : Option (Grid 12) := box27686_30_gram1878_leftRows.map Grid.ofRows
private theorem box27686_30_gram1878_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1878_run0 0 0 1 10 (114081575582837) false = box27686_30_gram1878_left := by decide +kernel

private def box27686_30_gram1878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1878_run0 0 0 1 10 (114081575582837) true).map Grid.toRows)
private def box27686_30_gram1878_right : Option (Grid 12) := box27686_30_gram1878_rightRows.map Grid.ofRows
private theorem box27686_30_gram1878_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1878_run0 0 0 1 10 (114081575582837) true = box27686_30_gram1878_right := by decide +kernel

private def box27686_30_gram1879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1878_left.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b861758273807387a1967186217621984061a5849381939173a6537653635253719731403191749783827352738073984387a175a184a1a471a371))).map Grid.toRows)
private def box27686_30_gram1879_run0 : Option (Grid 12) := box27686_30_gram1879_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1879_run0_eq : (box27686_30_gram1878_left.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b861758273807387a1967186217621984061a5849381939173a6537653635253719731403191749783827352738073984387a175a184a1a471a371)) = box27686_30_gram1879_run0 := by decide +kernel

private def box27686_30_gram1879_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1879_run0.bind (run row27686Orientation.signs 6 0x608280726072768160818261))).map Grid.toRows)
private def box27686_30_gram1879_run32 : Option (Grid 12) := box27686_30_gram1879_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1879_run32_eq : (box27686_30_gram1879_run0.bind (run row27686Orientation.signs 6 0x608280726072768160818261)) = box27686_30_gram1879_run32 := by decide +kernel

private theorem box27686_30_gram1879_run : box27686_30_gram1878_left.bind (run row27686Orientation.signs 38 0x608280726072768160818261862186b996b861758273807387a1967186217621984061a5849381939173a6537653635253719731403191749783827352738073984387a175a184a1a471a371) = box27686_30_gram1879_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x608280726072768160818261862186b996b861758273807387a1967186217621984061a5849381939173a6537653635253719731403191749783827352738073984387a175a184a1a471a371 box27686_30_gram1879_run0_eq (box27686_30_gram1879_run32_eq)

def box27686_30_gram1879 : Tree 12 := .close 38 0x608280726072768160818261862186b996b861758273807387a1967186217621984061a5849381939173a6537653635253719731403191749783827352738073984387a175a184a1a471a371
private theorem box27686_30_gram1879_checked : box27686_30_gram1879.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1878_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1879_run (by decide +kernel)

private def box27686_30_gram1880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1878_right.bind (run row27686Orientation.signs 32 0x98b6967186217621984086b996b8617598a397838273807387a184a19671973186217621a94061a584938193a653765391439043635253714031984043a78273527375a184a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram1880_run0 : Option (Grid 12) := box27686_30_gram1880_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1880_run0_eq : (box27686_30_gram1878_right.bind (run row27686Orientation.signs 32 0x98b6967186217621984086b996b8617598a397838273807387a184a19671973186217621a94061a584938193a653765391439043635253714031984043a78273527375a184a182a1a471a371)) = box27686_30_gram1880_run0 := by decide +kernel

private def box27686_30_gram1880_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1880_run0.bind (run row27686Orientation.signs 6 0x98b6967186217621984086b9))).map Grid.toRows)
private def box27686_30_gram1880_run32 : Option (Grid 12) := box27686_30_gram1880_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1880_run32_eq : (box27686_30_gram1880_run0.bind (run row27686Orientation.signs 6 0x98b6967186217621984086b9)) = box27686_30_gram1880_run32 := by decide +kernel

private theorem box27686_30_gram1880_run : box27686_30_gram1878_right.bind (run row27686Orientation.signs 38 0x98b6967186217621984086b996b8617598a397838273807387a184a19671973186217621a94061a584938193a653765391439043635253714031984043a78273527375a184a182a1a471a371) = box27686_30_gram1880_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x98b6967186217621984086b996b8617598a397838273807387a184a19671973186217621a94061a584938193a653765391439043635253714031984043a78273527375a184a182a1a471a371 box27686_30_gram1880_run0_eq (box27686_30_gram1880_run32_eq)

def box27686_30_gram1880 : Tree 12 := .close 38 0x98b6967186217621984086b996b8617598a397838273807387a184a19671973186217621a94061a584938193a653765391439043635253714031984043a78273527375a184a182a1a471a371
private theorem box27686_30_gram1880_checked : box27686_30_gram1880.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1878_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1880_run (by decide +kernel)

def box27686_30_gram1878 : Tree 12 := .split 9 0x217332708193914363725371437170313270 1 10 (114081575582837) box27686_30_gram1879 box27686_30_gram1880
private theorem box27686_30_gram1878_checked : box27686_30_gram1878.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1877_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1878_run box27686_30_gram1878_left_eq box27686_30_gram1878_right_eq box27686_30_gram1879_checked box27686_30_gram1880_checked

private def box27686_30_gram1881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1877_right.bind (run row27686Orientation.signs 10 0x6372819321737653914363723270537143717031))).map Grid.toRows)
private def box27686_30_gram1881_run0 : Option (Grid 12) := box27686_30_gram1881_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1881_run0_eq : (box27686_30_gram1877_right.bind (run row27686Orientation.signs 10 0x6372819321737653914363723270537143717031)) = box27686_30_gram1881_run0 := by decide +kernel

private theorem box27686_30_gram1881_run : box27686_30_gram1877_right.bind (run row27686Orientation.signs 10 0x6372819321737653914363723270537143717031) = box27686_30_gram1881_run0 :=
  box27686_30_gram1881_run0_eq

private def box27686_30_gram1881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1881_run0 0 0 1 10 (114081575582837) false).map Grid.toRows)
private def box27686_30_gram1881_left : Option (Grid 12) := box27686_30_gram1881_leftRows.map Grid.ofRows
private theorem box27686_30_gram1881_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1881_run0 0 0 1 10 (114081575582837) false = box27686_30_gram1881_left := by decide +kernel

private def box27686_30_gram1881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1881_run0 0 0 1 10 (114081575582837) true).map Grid.toRows)
private def box27686_30_gram1881_right : Option (Grid 12) := box27686_30_gram1881_rightRows.map Grid.ofRows
private theorem box27686_30_gram1881_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1881_run0 0 0 1 10 (114081575582837) true = box27686_30_gram1881_right := by decide +kernel

private def box27686_30_gram1882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1881_left.bind (run row27686Orientation.signs 32 0x98b69671973186217621984096b86175917497838273807387a184a1903186217621984061a5849381939173a653765363525371917497838273527387a175a184a182a1a371))).map Grid.toRows)
private def box27686_30_gram1882_run0 : Option (Grid 12) := box27686_30_gram1882_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1882_run0_eq : (box27686_30_gram1881_left.bind (run row27686Orientation.signs 32 0x98b69671973186217621984096b86175917497838273807387a184a1903186217621984061a5849381939173a653765363525371917497838273527387a175a184a182a1a371)) = box27686_30_gram1882_run0 := by decide +kernel

private def box27686_30_gram1882_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1882_run0.bind (run row27686Orientation.signs 3 0x98b696719731))).map Grid.toRows)
private def box27686_30_gram1882_run32 : Option (Grid 12) := box27686_30_gram1882_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1882_run32_eq : (box27686_30_gram1882_run0.bind (run row27686Orientation.signs 3 0x98b696719731)) = box27686_30_gram1882_run32 := by decide +kernel

private theorem box27686_30_gram1882_run : box27686_30_gram1881_left.bind (run row27686Orientation.signs 35 0x98b69671973186217621984096b86175917497838273807387a184a1903186217621984061a5849381939173a653765363525371917497838273527387a175a184a182a1a371) = box27686_30_gram1882_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x98b69671973186217621984096b86175917497838273807387a184a1903186217621984061a5849381939173a653765363525371917497838273527387a175a184a182a1a371 box27686_30_gram1882_run0_eq (box27686_30_gram1882_run32_eq)

def box27686_30_gram1882 : Tree 12 := .close 35 0x98b69671973186217621984096b86175917497838273807387a184a1903186217621984061a5849381939173a653765363525371917497838273527387a175a184a182a1a371
private theorem box27686_30_gram1882_checked : box27686_30_gram1882.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1881_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1882_run (by decide +kernel)

private def box27686_30_gram1883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1881_right.bind (run row27686Orientation.signs 31 0x409898b696718621762196b861759783973186217621984061a5849381938273a6537653914363525371403143a75273807387a175a184a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram1883_run0 : Option (Grid 12) := box27686_30_gram1883_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1883_run0_eq : (box27686_30_gram1881_right.bind (run row27686Orientation.signs 31 0x409898b696718621762196b861759783973186217621984061a5849381938273a6537653914363525371403143a75273807387a175a184a182a1a471a371)) = box27686_30_gram1883_run0 := by decide +kernel

private theorem box27686_30_gram1883_run : box27686_30_gram1881_right.bind (run row27686Orientation.signs 31 0x409898b696718621762196b861759783973186217621984061a5849381938273a6537653914363525371403143a75273807387a175a184a182a1a471a371) = box27686_30_gram1883_run0 :=
  box27686_30_gram1883_run0_eq

def box27686_30_gram1883 : Tree 12 := .close 31 0x409898b696718621762196b861759783973186217621984061a5849381938273a6537653914363525371403143a75273807387a175a184a182a1a471a371
private theorem box27686_30_gram1883_checked : box27686_30_gram1883.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1881_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1883_run (by decide +kernel)

def box27686_30_gram1881 : Tree 12 := .split 10 0x6372819321737653914363723270537143717031 1 10 (114081575582837) box27686_30_gram1882 box27686_30_gram1883
private theorem box27686_30_gram1881_checked : box27686_30_gram1881.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1877_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1881_run box27686_30_gram1881_left_eq box27686_30_gram1881_right_eq box27686_30_gram1882_checked box27686_30_gram1883_checked

def box27686_30_gram1877 : Tree 12 := .split 21 0x984084a7807387a181939840849380734031984084a787a380a3a073914387a175a1a471a37143717031 3 7 (74600751203487) box27686_30_gram1878 box27686_30_gram1881
private theorem box27686_30_gram1877_checked : box27686_30_gram1877.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1875_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1877_run box27686_30_gram1877_left_eq box27686_30_gram1877_right_eq box27686_30_gram1878_checked box27686_30_gram1881_checked

def box27686_30_gram1875 : Tree 12 := .split 1 0x87a1 1 7 (-62734214503372) box27686_30_gram1876 box27686_30_gram1877
private theorem box27686_30_gram1875_checked : box27686_30_gram1875.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1869_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1875_run box27686_30_gram1875_left_eq box27686_30_gram1875_right_eq box27686_30_gram1876_checked box27686_30_gram1877_checked

def box27686_30_gram1869 : Tree 12 := .split 8 0x403192304371327043a75073a3717031 1 10 (108467895340888) box27686_30_gram1870 box27686_30_gram1875
theorem box27686_30_gram1869_checked : box27686_30_gram1869.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1868_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1869_run box27686_30_gram1869_left_eq box27686_30_gram1869_right_eq box27686_30_gram1870_checked box27686_30_gram1875_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
