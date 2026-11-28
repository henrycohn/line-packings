module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram1817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1816_left.bind (run row27686Orientation.signs 5 0xa05150737051507375a1))).map Grid.toRows)
private def box27686_23_gram1817_run0 : Option (Grid 12) := box27686_23_gram1817_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1817_run0_eq : (box27686_23_gram1816_left.bind (run row27686Orientation.signs 5 0xa05150737051507375a1)) = box27686_23_gram1817_run0 := by decide +kernel

private theorem box27686_23_gram1817_run : box27686_23_gram1816_left.bind (run row27686Orientation.signs 5 0xa05150737051507375a1) = box27686_23_gram1817_run0 :=
  box27686_23_gram1817_run0_eq

private def box27686_23_gram1817_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1817_run0 0 0 3 7 (78023174260863) false).map Grid.toRows)
private def box27686_23_gram1817_left : Option (Grid 12) := box27686_23_gram1817_leftRows.map Grid.ofRows
private theorem box27686_23_gram1817_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1817_run0 0 0 3 7 (78023174260863) false = box27686_23_gram1817_left := by decide +kernel

private def box27686_23_gram1817_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1817_run0 0 0 3 7 (78023174260863) true).map Grid.toRows)
private def box27686_23_gram1817_right : Option (Grid 12) := box27686_23_gram1817_rightRows.map Grid.ofRows
private theorem box27686_23_gram1817_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1817_run0 0 0 3 7 (78023174260863) true = box27686_23_gram1817_right := by decide +kernel

private def box27686_23_gram1818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1817_left.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_23_gram1818_run0 : Option (Grid 12) := box27686_23_gram1818_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1818_run0_eq : (box27686_23_gram1817_left.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_23_gram1818_run0 := by decide +kernel

private theorem box27686_23_gram1818_run : box27686_23_gram1817_left.bind (run row27686Orientation.signs 2 0x40314371) = box27686_23_gram1818_run0 :=
  box27686_23_gram1818_run0_eq

private def box27686_23_gram1818_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1818_run0 0 0 1 7 (-82972851789727) false).map Grid.toRows)
private def box27686_23_gram1818_left : Option (Grid 12) := box27686_23_gram1818_leftRows.map Grid.ofRows
private theorem box27686_23_gram1818_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1818_run0 0 0 1 7 (-82972851789727) false = box27686_23_gram1818_left := by decide +kernel

private def box27686_23_gram1818_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1818_run0 0 0 1 7 (-82972851789727) true).map Grid.toRows)
private def box27686_23_gram1818_right : Option (Grid 12) := box27686_23_gram1818_rightRows.map Grid.ofRows
private theorem box27686_23_gram1818_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1818_run0 0 0 1 7 (-82972851789727) true = box27686_23_gram1818_right := by decide +kernel

private def box27686_23_gram1819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1818_left.bind (run row27686Orientation.signs 26 0x81939840849384a0984080736372503184a0327084a787a3a0738073a341403191739143a471a371637153714371327175317031))).map Grid.toRows)
private def box27686_23_gram1819_run0 : Option (Grid 12) := box27686_23_gram1819_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1819_run0_eq : (box27686_23_gram1818_left.bind (run row27686Orientation.signs 26 0x81939840849384a0984080736372503184a0327084a787a3a0738073a341403191739143a471a371637153714371327175317031)) = box27686_23_gram1819_run0 := by decide +kernel

private theorem box27686_23_gram1819_run : box27686_23_gram1818_left.bind (run row27686Orientation.signs 26 0x81939840849384a0984080736372503184a0327084a787a3a0738073a341403191739143a471a371637153714371327175317031) = box27686_23_gram1819_run0 :=
  box27686_23_gram1819_run0_eq

private def box27686_23_gram1819_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1819_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram1819_left : Option (Grid 12) := box27686_23_gram1819_leftRows.map Grid.ofRows
private theorem box27686_23_gram1819_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1819_run0 0 0 1 10 (128517674419536) false = box27686_23_gram1819_left := by decide +kernel

private def box27686_23_gram1819_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1819_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram1819_right : Option (Grid 12) := box27686_23_gram1819_rightRows.map Grid.ofRows
private theorem box27686_23_gram1819_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1819_run0 0 0 1 10 (128517674419536) true = box27686_23_gram1819_right := by decide +kernel

private def box27686_23_gram1820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1819_left.bind (run row27686Orientation.signs 24 0xa184819384a091a0a4908490a98090a880a4a0849174849397838073984387a184a0a940984087a380a3a471a051a341))).map Grid.toRows)
private def box27686_23_gram1820_run0 : Option (Grid 12) := box27686_23_gram1820_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1820_run0_eq : (box27686_23_gram1819_left.bind (run row27686Orientation.signs 24 0xa184819384a091a0a4908490a98090a880a4a0849174849397838073984387a184a0a940984087a380a3a471a051a341)) = box27686_23_gram1820_run0 := by decide +kernel

private theorem box27686_23_gram1820_run : box27686_23_gram1819_left.bind (run row27686Orientation.signs 24 0xa184819384a091a0a4908490a98090a880a4a0849174849397838073984387a184a0a940984087a380a3a471a051a341) = box27686_23_gram1820_run0 :=
  box27686_23_gram1820_run0_eq

def box27686_23_gram1820 : Tree 12 := .close 24 0xa184819384a091a0a4908490a98090a880a4a0849174849397838073984387a184a0a940984087a380a3a471a051a341
private theorem box27686_23_gram1820_checked : box27686_23_gram1820.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1819_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1820_run (by decide +kernel)

private def box27686_23_gram1821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1819_right.bind (run row27686Orientation.signs 32 0x98b696759671862176219740954086b996b861a59783a621862182a0984086b961a598a396a3807382718741a62187a084a0a940984061a590a3a983a2738073a6536352a341403187a084a0213084938193527380739543637243513270a940984084a787a37653547153717051a341a675a07375a1a471a051a341))).map Grid.toRows)
private def box27686_23_gram1821_run0 : Option (Grid 12) := box27686_23_gram1821_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1821_run0_eq : (box27686_23_gram1819_right.bind (run row27686Orientation.signs 32 0x98b696759671862176219740954086b996b861a59783a621862182a0984086b961a598a396a3807382718741a62187a084a0a940984061a590a3a983a2738073a6536352a341403187a084a0213084938193527380739543637243513270a940984084a787a37653547153717051a341a675a07375a1a471a051a341)) = box27686_23_gram1821_run0 := by decide +kernel

private def box27686_23_gram1821_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1821_run0.bind (run row27686Orientation.signs 30 0x98b696759671862176219740954086b996b861a59783a621862182a0984086b961a598a396a3807382718741a62187a084a0a940984061a590a3a983))).map Grid.toRows)
private def box27686_23_gram1821_run32 : Option (Grid 12) := box27686_23_gram1821_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1821_run32_eq : (box27686_23_gram1821_run0.bind (run row27686Orientation.signs 30 0x98b696759671862176219740954086b996b861a59783a621862182a0984086b961a598a396a3807382718741a62187a084a0a940984061a590a3a983)) = box27686_23_gram1821_run32 := by decide +kernel

private theorem box27686_23_gram1821_run : box27686_23_gram1819_right.bind (run row27686Orientation.signs 62 0x98b696759671862176219740954086b996b861a59783a621862182a0984086b961a598a396a3807382718741a62187a084a0a940984061a590a3a983a2738073a6536352a341403187a084a0213084938193527380739543637243513270a940984084a787a37653547153717051a341a675a07375a1a471a051a341) = box27686_23_gram1821_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x98b696759671862176219740954086b996b861a59783a621862182a0984086b961a598a396a3807382718741a62187a084a0a940984061a590a3a983a2738073a6536352a341403187a084a0213084938193527380739543637243513270a940984084a787a37653547153717051a341a675a07375a1a471a051a341 box27686_23_gram1821_run0_eq (box27686_23_gram1821_run32_eq)

def box27686_23_gram1821 : Tree 12 := .close 62 0x98b696759671862176219740954086b996b861a59783a621862182a0984086b961a598a396a3807382718741a62187a084a0a940984061a590a3a983a2738073a6536352a341403187a084a0213084938193527380739543637243513270a940984084a787a37653547153717051a341a675a07375a1a471a051a341
private theorem box27686_23_gram1821_checked : box27686_23_gram1821.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1819_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1821_run (by decide +kernel)

def box27686_23_gram1819 : Tree 12 := .split 26 0x81939840849384a0984080736372503184a0327084a787a3a0738073a341403191739143a471a371637153714371327175317031 1 10 (128517674419536) box27686_23_gram1820 box27686_23_gram1821
private theorem box27686_23_gram1819_checked : box27686_23_gram1819.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1818_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1819_run box27686_23_gram1819_left_eq box27686_23_gram1819_right_eq box27686_23_gram1820_checked box27686_23_gram1821_checked

private def box27686_23_gram1822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1818_right.bind (run row27686Orientation.signs 14 0x9840849380734031984084a787a3849380739143a471a37143717031))).map Grid.toRows)
private def box27686_23_gram1822_run0 : Option (Grid 12) := box27686_23_gram1822_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1822_run0_eq : (box27686_23_gram1818_right.bind (run row27686Orientation.signs 14 0x9840849380734031984084a787a3849380739143a471a37143717031)) = box27686_23_gram1822_run0 := by decide +kernel

private theorem box27686_23_gram1822_run : box27686_23_gram1818_right.bind (run row27686Orientation.signs 14 0x9840849380734031984084a787a3849380739143a471a37143717031) = box27686_23_gram1822_run0 :=
  box27686_23_gram1822_run0_eq

private def box27686_23_gram1822_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1822_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram1822_left : Option (Grid 12) := box27686_23_gram1822_leftRows.map Grid.ofRows
private theorem box27686_23_gram1822_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1822_run0 0 0 1 10 (128517674419536) false = box27686_23_gram1822_left := by decide +kernel

private def box27686_23_gram1822_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1822_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram1822_right : Option (Grid 12) := box27686_23_gram1822_rightRows.map Grid.ofRows
private theorem box27686_23_gram1822_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1822_run0 0 0 1 10 (128517674419536) true = box27686_23_gram1822_right := by decide +kernel

private def box27686_23_gram1823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1822_left.bind (run row27686Orientation.signs 32 0x4310409884a743a7a487a3879873807387a1874197319031849098409174819397839173807387a1903184a098409174819397839173807387a184a091748193978387a1874198a084938193807398a084a0a94087a380a3a983a073a471a371a051))).map Grid.toRows)
private def box27686_23_gram1823_run0 : Option (Grid 12) := box27686_23_gram1823_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1823_run0_eq : (box27686_23_gram1822_left.bind (run row27686Orientation.signs 32 0x4310409884a743a7a487a3879873807387a1874197319031849098409174819397839173807387a1903184a098409174819397839173807387a184a091748193978387a1874198a084938193807398a084a0a94087a380a3a983a073a471a371a051)) = box27686_23_gram1823_run0 := by decide +kernel

private def box27686_23_gram1823_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1823_run0.bind (run row27686Orientation.signs 17 0x4310409884a743a7a487a3879873807387a187419731903184909840917481939783))).map Grid.toRows)
private def box27686_23_gram1823_run32 : Option (Grid 12) := box27686_23_gram1823_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1823_run32_eq : (box27686_23_gram1823_run0.bind (run row27686Orientation.signs 17 0x4310409884a743a7a487a3879873807387a187419731903184909840917481939783)) = box27686_23_gram1823_run32 := by decide +kernel

private theorem box27686_23_gram1823_run : box27686_23_gram1822_left.bind (run row27686Orientation.signs 49 0x4310409884a743a7a487a3879873807387a1874197319031849098409174819397839173807387a1903184a098409174819397839173807387a184a091748193978387a1874198a084938193807398a084a0a94087a380a3a983a073a471a371a051) = box27686_23_gram1823_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x4310409884a743a7a487a3879873807387a1874197319031849098409174819397839173807387a1903184a098409174819397839173807387a184a091748193978387a1874198a084938193807398a084a0a94087a380a3a983a073a471a371a051 box27686_23_gram1823_run0_eq (box27686_23_gram1823_run32_eq)

def box27686_23_gram1823 : Tree 12 := .close 49 0x4310409884a743a7a487a3879873807387a1874197319031849098409174819397839173807387a1903184a098409174819397839173807387a184a091748193978387a1874198a084938193807398a084a0a94087a380a3a983a073a471a371a051
private theorem box27686_23_gram1823_checked : box27686_23_gram1823.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1822_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1823_run (by decide +kernel)

private def box27686_23_gram1824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1822_right.bind (run row27686Orientation.signs 8 0x984084938073984084a787a375a1a371))).map Grid.toRows)
private def box27686_23_gram1824_run0 : Option (Grid 12) := box27686_23_gram1824_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1824_run0_eq : (box27686_23_gram1822_right.bind (run row27686Orientation.signs 8 0x984084938073984084a787a375a1a371)) = box27686_23_gram1824_run0 := by decide +kernel

private theorem box27686_23_gram1824_run : box27686_23_gram1822_right.bind (run row27686Orientation.signs 8 0x984084938073984084a787a375a1a371) = box27686_23_gram1824_run0 :=
  box27686_23_gram1824_run0_eq

private def box27686_23_gram1824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1824_run0 0 0 3 7 (72105086089915) false).map Grid.toRows)
private def box27686_23_gram1824_left : Option (Grid 12) := box27686_23_gram1824_leftRows.map Grid.ofRows
private theorem box27686_23_gram1824_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1824_run0 0 0 3 7 (72105086089915) false = box27686_23_gram1824_left := by decide +kernel

private def box27686_23_gram1824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1824_run0 0 0 3 7 (72105086089915) true).map Grid.toRows)
private def box27686_23_gram1824_right : Option (Grid 12) := box27686_23_gram1824_rightRows.map Grid.ofRows
private theorem box27686_23_gram1824_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1824_run0 0 0 3 7 (72105086089915) true = box27686_23_gram1824_right := by decide +kernel

private def box27686_23_gram1825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1824_left.bind (run row27686Orientation.signs 32 0x98b6967186217621984086b996b896a561a597838273807387a195718741a621862184a0984061a58193827380738741a62184a0984061a58073a653765363528741a940974081939783a273527321739843904363728471a05150314031327084a787a38493a983765391436372a3715371437170313270))).map Grid.toRows)
private def box27686_23_gram1825_run0 : Option (Grid 12) := box27686_23_gram1825_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1825_run0_eq : (box27686_23_gram1824_left.bind (run row27686Orientation.signs 32 0x98b6967186217621984086b996b896a561a597838273807387a195718741a621862184a0984061a58193827380738741a62184a0984061a58073a653765363528741a940974081939783a273527321739843904363728471a05150314031327084a787a38493a983765391436372a3715371437170313270)) = box27686_23_gram1825_run0 := by decide +kernel

private def box27686_23_gram1825_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1825_run0.bind (run row27686Orientation.signs 28 0x98b6967186217621984086b996b896a561a597838273807387a195718741a621862184a0984061a58193827380738741a62184a0984061a5))).map Grid.toRows)
private def box27686_23_gram1825_run32 : Option (Grid 12) := box27686_23_gram1825_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1825_run32_eq : (box27686_23_gram1825_run0.bind (run row27686Orientation.signs 28 0x98b6967186217621984086b996b896a561a597838273807387a195718741a621862184a0984061a58193827380738741a62184a0984061a5)) = box27686_23_gram1825_run32 := by decide +kernel

private theorem box27686_23_gram1825_run : box27686_23_gram1824_left.bind (run row27686Orientation.signs 60 0x98b6967186217621984086b996b896a561a597838273807387a195718741a621862184a0984061a58193827380738741a62184a0984061a58073a653765363528741a940974081939783a273527321739843904363728471a05150314031327084a787a38493a983765391436372a3715371437170313270) = box27686_23_gram1825_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x98b6967186217621984086b996b896a561a597838273807387a195718741a621862184a0984061a58193827380738741a62184a0984061a58073a653765363528741a940974081939783a273527321739843904363728471a05150314031327084a787a38493a983765391436372a3715371437170313270 box27686_23_gram1825_run0_eq (box27686_23_gram1825_run32_eq)

def box27686_23_gram1825 : Tree 12 := .close 60 0x98b6967186217621984086b996b896a561a597838273807387a195718741a621862184a0984061a58193827380738741a62184a0984061a58073a653765363528741a940974081939783a273527321739843904363728471a05150314031327084a787a38493a983765391436372a3715371437170313270
private theorem box27686_23_gram1825_checked : box27686_23_gram1825.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1824_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1825_run (by decide +kernel)

private def box27686_23_gram1826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1824_right.bind (run row27686Orientation.signs 32 0x98b6967186217621984086b996b896a561a58193827391738741a621862184a0984061a597838273807387a195718741a62184a061a581938073a6539843635297409783a2735273217390436372a051403184a03270a94087a38493a983a0738073765391436372a37153714371327170313270))).map Grid.toRows)
private def box27686_23_gram1826_run0 : Option (Grid 12) := box27686_23_gram1826_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1826_run0_eq : (box27686_23_gram1824_right.bind (run row27686Orientation.signs 32 0x98b6967186217621984086b996b896a561a58193827391738741a621862184a0984061a597838273807387a195718741a62184a061a581938073a6539843635297409783a2735273217390436372a051403184a03270a94087a38493a983a0738073765391436372a37153714371327170313270)) = box27686_23_gram1826_run0 := by decide +kernel

private def box27686_23_gram1826_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1826_run0.bind (run row27686Orientation.signs 26 0x98b6967186217621984086b996b896a561a58193827391738741a621862184a0984061a597838273807387a195718741a62184a0))).map Grid.toRows)
private def box27686_23_gram1826_run32 : Option (Grid 12) := box27686_23_gram1826_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1826_run32_eq : (box27686_23_gram1826_run0.bind (run row27686Orientation.signs 26 0x98b6967186217621984086b996b896a561a58193827391738741a621862184a0984061a597838273807387a195718741a62184a0)) = box27686_23_gram1826_run32 := by decide +kernel

private theorem box27686_23_gram1826_run : box27686_23_gram1824_right.bind (run row27686Orientation.signs 58 0x98b6967186217621984086b996b896a561a58193827391738741a621862184a0984061a597838273807387a195718741a62184a061a581938073a6539843635297409783a2735273217390436372a051403184a03270a94087a38493a983a0738073765391436372a37153714371327170313270) = box27686_23_gram1826_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x98b6967186217621984086b996b896a561a58193827391738741a621862184a0984061a597838273807387a195718741a62184a061a581938073a6539843635297409783a2735273217390436372a051403184a03270a94087a38493a983a0738073765391436372a37153714371327170313270 box27686_23_gram1826_run0_eq (box27686_23_gram1826_run32_eq)

def box27686_23_gram1826 : Tree 12 := .close 58 0x98b6967186217621984086b996b896a561a58193827391738741a621862184a0984061a597838273807387a195718741a62184a061a581938073a6539843635297409783a2735273217390436372a051403184a03270a94087a38493a983a0738073765391436372a37153714371327170313270
private theorem box27686_23_gram1826_checked : box27686_23_gram1826.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1824_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1826_run (by decide +kernel)

def box27686_23_gram1824 : Tree 12 := .split 8 0x984084938073984084a787a375a1a371 3 7 (72105086089915) box27686_23_gram1825 box27686_23_gram1826
private theorem box27686_23_gram1824_checked : box27686_23_gram1824.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1822_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1824_run box27686_23_gram1824_left_eq box27686_23_gram1824_right_eq box27686_23_gram1825_checked box27686_23_gram1826_checked

def box27686_23_gram1822 : Tree 12 := .split 14 0x9840849380734031984084a787a3849380739143a471a37143717031 1 10 (128517674419536) box27686_23_gram1823 box27686_23_gram1824
private theorem box27686_23_gram1822_checked : box27686_23_gram1822.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1818_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1822_run box27686_23_gram1822_left_eq box27686_23_gram1822_right_eq box27686_23_gram1823_checked box27686_23_gram1824_checked

def box27686_23_gram1818 : Tree 12 := .split 2 0x40314371 1 7 (-82972851789727) box27686_23_gram1819 box27686_23_gram1822
private theorem box27686_23_gram1818_checked : box27686_23_gram1818.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1817_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1818_run box27686_23_gram1818_left_eq box27686_23_gram1818_right_eq box27686_23_gram1819_checked box27686_23_gram1822_checked

private def box27686_23_gram1827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1817_right.bind (run row27686Orientation.signs 2 0x32717531))).map Grid.toRows)
private def box27686_23_gram1827_run0 : Option (Grid 12) := box27686_23_gram1827_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1827_run0_eq : (box27686_23_gram1817_right.bind (run row27686Orientation.signs 2 0x32717531)) = box27686_23_gram1827_run0 := by decide +kernel

private theorem box27686_23_gram1827_run : box27686_23_gram1817_right.bind (run row27686Orientation.signs 2 0x32717531) = box27686_23_gram1827_run0 :=
  box27686_23_gram1827_run0_eq

private def box27686_23_gram1827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1827_run0 0 0 1 7 (-82972851789727) false).map Grid.toRows)
private def box27686_23_gram1827_left : Option (Grid 12) := box27686_23_gram1827_leftRows.map Grid.ofRows
private theorem box27686_23_gram1827_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1827_run0 0 0 1 7 (-82972851789727) false = box27686_23_gram1827_left := by decide +kernel

private def box27686_23_gram1827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1827_run0 0 0 1 7 (-82972851789727) true).map Grid.toRows)
private def box27686_23_gram1827_right : Option (Grid 12) := box27686_23_gram1827_rightRows.map Grid.ofRows
private theorem box27686_23_gram1827_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1827_run0 0 0 1 7 (-82972851789727) true = box27686_23_gram1827_right := by decide +kernel

private def box27686_23_gram1828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1827_left.bind (run row27686Orientation.signs 26 0x93a8a398a37598a3a983537198a0a940984084a7a37575a1a471a051403187a0a1758493a073807375a1a3715371437175317031))).map Grid.toRows)
private def box27686_23_gram1828_run0 : Option (Grid 12) := box27686_23_gram1828_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1828_run0_eq : (box27686_23_gram1827_left.bind (run row27686Orientation.signs 26 0x93a8a398a37598a3a983537198a0a940984084a7a37575a1a471a051403187a0a1758493a073807375a1a3715371437175317031)) = box27686_23_gram1828_run0 := by decide +kernel

private theorem box27686_23_gram1828_run : box27686_23_gram1827_left.bind (run row27686Orientation.signs 26 0x93a8a398a37598a3a983537198a0a940984084a7a37575a1a471a051403187a0a1758493a073807375a1a3715371437175317031) = box27686_23_gram1828_run0 :=
  box27686_23_gram1828_run0_eq

def box27686_23_gram1828 : Tree 12 := .close 26 0x93a8a398a37598a3a983537198a0a940984084a7a37575a1a471a051403187a0a1758493a073807375a1a3715371437175317031
private theorem box27686_23_gram1828_checked : box27686_23_gram1828.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1827_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1828_run (by decide +kernel)

private def box27686_23_gram1829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1827_right.bind (run row27686Orientation.signs 21 0x6372849381939840849384a0327098409741403184a084a787a3a073807350739143a471a37143717031))).map Grid.toRows)
private def box27686_23_gram1829_run0 : Option (Grid 12) := box27686_23_gram1829_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1829_run0_eq : (box27686_23_gram1827_right.bind (run row27686Orientation.signs 21 0x6372849381939840849384a0327098409741403184a084a787a3a073807350739143a471a37143717031)) = box27686_23_gram1829_run0 := by decide +kernel

private theorem box27686_23_gram1829_run : box27686_23_gram1827_right.bind (run row27686Orientation.signs 21 0x6372849381939840849384a0327098409741403184a084a787a3a073807350739143a471a37143717031) = box27686_23_gram1829_run0 :=
  box27686_23_gram1829_run0_eq

private def box27686_23_gram1829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1829_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram1829_left : Option (Grid 12) := box27686_23_gram1829_leftRows.map Grid.ofRows
private theorem box27686_23_gram1829_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1829_run0 0 0 1 10 (128517674419536) false = box27686_23_gram1829_left := by decide +kernel

private def box27686_23_gram1829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1829_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram1829_right : Option (Grid 12) := box27686_23_gram1829_rightRows.map Grid.ofRows
private theorem box27686_23_gram1829_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1829_run0 0 0 1 10 (128517674419536) true = box27686_23_gram1829_right := by decide +kernel

private def box27686_23_gram1830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1829_left.bind (run row27686Orientation.signs 32 0x91749783917397a187a1874184a08490a980984090a8a08491748193978391738173807387a1a481874184a08490a94098409174819397839173807387a19031917481939783917387a1a0518741503184a09174849381939783807387a15371874198a084a0a94087a380a3a07375a1a471a371a051))).map Grid.toRows)
private def box27686_23_gram1830_run0 : Option (Grid 12) := box27686_23_gram1830_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1830_run0_eq : (box27686_23_gram1829_left.bind (run row27686Orientation.signs 32 0x91749783917397a187a1874184a08490a980984090a8a08491748193978391738173807387a1a481874184a08490a94098409174819397839173807387a19031917481939783917387a1a0518741503184a09174849381939783807387a15371874198a084a0a94087a380a3a07375a1a471a371a051)) = box27686_23_gram1830_run0 := by decide +kernel

private def box27686_23_gram1830_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1830_run0.bind (run row27686Orientation.signs 27 0x91749783917397a187a1874184a08490a980984090a8a08491748193978391738173807387a1a481874184a08490a940984091748193))).map Grid.toRows)
private def box27686_23_gram1830_run32 : Option (Grid 12) := box27686_23_gram1830_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1830_run32_eq : (box27686_23_gram1830_run0.bind (run row27686Orientation.signs 27 0x91749783917397a187a1874184a08490a980984090a8a08491748193978391738173807387a1a481874184a08490a940984091748193)) = box27686_23_gram1830_run32 := by decide +kernel

private theorem box27686_23_gram1830_run : box27686_23_gram1829_left.bind (run row27686Orientation.signs 59 0x91749783917397a187a1874184a08490a980984090a8a08491748193978391738173807387a1a481874184a08490a94098409174819397839173807387a19031917481939783917387a1a0518741503184a09174849381939783807387a15371874198a084a0a94087a380a3a07375a1a471a371a051) = box27686_23_gram1830_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x91749783917397a187a1874184a08490a980984090a8a08491748193978391738173807387a1a481874184a08490a94098409174819397839173807387a19031917481939783917387a1a0518741503184a09174849381939783807387a15371874198a084a0a94087a380a3a07375a1a471a371a051 box27686_23_gram1830_run0_eq (box27686_23_gram1830_run32_eq)

def box27686_23_gram1830 : Tree 12 := .close 59 0x91749783917397a187a1874184a08490a980984090a8a08491748193978391738173807387a1a481874184a08490a94098409174819397839173807387a19031917481939783917387a1a0518741503184a09174849381939783807387a15371874198a084a0a94087a380a3a07375a1a471a371a051
private theorem box27686_23_gram1830_checked : box27686_23_gram1830.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1829_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1830_run (by decide +kernel)

private def box27686_23_gram1831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1829_right.bind (run row27686Orientation.signs 32 0x862186b996b898b69675617582618621762182a0984086b99675617580739671762187a0984061a58073a62187a084a061a58073a62187a061a580739571a621615240319540213087a384938193a2735273765391436372a3514351a0515031327098409740765354715371705184a075a1a471a051))).map Grid.toRows)
private def box27686_23_gram1831_run0 : Option (Grid 12) := box27686_23_gram1831_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1831_run0_eq : (box27686_23_gram1829_right.bind (run row27686Orientation.signs 32 0x862186b996b898b69675617582618621762182a0984086b99675617580739671762187a0984061a58073a62187a084a061a58073a62187a061a580739571a621615240319540213087a384938193a2735273765391436372a3514351a0515031327098409740765354715371705184a075a1a471a051)) = box27686_23_gram1831_run0 := by decide +kernel

private def box27686_23_gram1831_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1831_run0.bind (run row27686Orientation.signs 27 0x862186b996b898b69675617582618621762182a0984086b99675617580739671762187a0984061a58073a62187a084a061a58073a621))).map Grid.toRows)
private def box27686_23_gram1831_run32 : Option (Grid 12) := box27686_23_gram1831_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1831_run32_eq : (box27686_23_gram1831_run0.bind (run row27686Orientation.signs 27 0x862186b996b898b69675617582618621762182a0984086b99675617580739671762187a0984061a58073a62187a084a061a58073a621)) = box27686_23_gram1831_run32 := by decide +kernel

private theorem box27686_23_gram1831_run : box27686_23_gram1829_right.bind (run row27686Orientation.signs 59 0x862186b996b898b69675617582618621762182a0984086b99675617580739671762187a0984061a58073a62187a084a061a58073a62187a061a580739571a621615240319540213087a384938193a2735273765391436372a3514351a0515031327098409740765354715371705184a075a1a471a051) = box27686_23_gram1831_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x862186b996b898b69675617582618621762182a0984086b99675617580739671762187a0984061a58073a62187a084a061a58073a62187a061a580739571a621615240319540213087a384938193a2735273765391436372a3514351a0515031327098409740765354715371705184a075a1a471a051 box27686_23_gram1831_run0_eq (box27686_23_gram1831_run32_eq)

def box27686_23_gram1831 : Tree 12 := .close 59 0x862186b996b898b69675617582618621762182a0984086b99675617580739671762187a0984061a58073a62187a084a061a58073a62187a061a580739571a621615240319540213087a384938193a2735273765391436372a3514351a0515031327098409740765354715371705184a075a1a471a051
private theorem box27686_23_gram1831_checked : box27686_23_gram1831.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1829_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1831_run (by decide +kernel)

def box27686_23_gram1829 : Tree 12 := .split 21 0x6372849381939840849384a0327098409741403184a084a787a3a073807350739143a471a37143717031 1 10 (128517674419536) box27686_23_gram1830 box27686_23_gram1831
private theorem box27686_23_gram1829_checked : box27686_23_gram1829.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1827_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1829_run box27686_23_gram1829_left_eq box27686_23_gram1829_right_eq box27686_23_gram1830_checked box27686_23_gram1831_checked

def box27686_23_gram1827 : Tree 12 := .split 2 0x32717531 1 7 (-82972851789727) box27686_23_gram1828 box27686_23_gram1829
private theorem box27686_23_gram1827_checked : box27686_23_gram1827.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1817_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1827_run box27686_23_gram1827_left_eq box27686_23_gram1827_right_eq box27686_23_gram1828_checked box27686_23_gram1829_checked

def box27686_23_gram1817 : Tree 12 := .split 5 0xa05150737051507375a1 3 7 (78023174260863) box27686_23_gram1818 box27686_23_gram1827
theorem box27686_23_gram1817_checked : box27686_23_gram1817.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1816_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1817_run box27686_23_gram1817_left_eq box27686_23_gram1817_right_eq box27686_23_gram1818_checked box27686_23_gram1827_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
