module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram1556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1544_right.bind (run row27686Orientation.signs 8 0x4031923050734371327043a7a3717031))).map Grid.toRows)
private def box27686_27_gram1556_run0 : Option (Grid 12) := box27686_27_gram1556_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1556_run0_eq : (box27686_27_gram1544_right.bind (run row27686Orientation.signs 8 0x4031923050734371327043a7a3717031)) = box27686_27_gram1556_run0 := by decide +kernel

private theorem box27686_27_gram1556_run : box27686_27_gram1544_right.bind (run row27686Orientation.signs 8 0x4031923050734371327043a7a3717031) = box27686_27_gram1556_run0 :=
  box27686_27_gram1556_run0_eq

private def box27686_27_gram1556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1556_run0 0 0 1 10 (107299416468302) false).map Grid.toRows)
private def box27686_27_gram1556_left : Option (Grid 12) := box27686_27_gram1556_leftRows.map Grid.ofRows
private theorem box27686_27_gram1556_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1556_run0 0 0 1 10 (107299416468302) false = box27686_27_gram1556_left := by decide +kernel

private def box27686_27_gram1556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1556_run0 0 0 1 10 (107299416468302) true).map Grid.toRows)
private def box27686_27_gram1556_right : Option (Grid 12) := box27686_27_gram1556_rightRows.map Grid.ofRows
private theorem box27686_27_gram1556_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1556_run0 0 0 1 10 (107299416468302) true = box27686_27_gram1556_right := by decide +kernel

private def box27686_27_gram1557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1556_left.bind (run row27686Orientation.signs 32 0x52b6b2655273b56275a1b281534121803270b19843a782a7b597b197a487a38771949174819397838273527391738173807387a175a154a1b78170819571a471973187317194b184917481939783b1839173817387a175a132709840b3987194709491748193978391738173807387a14081847184909840b7949174819397839173807387a191748193978387a184a184a084909174819397839173807387a191748193978387a1917481939783917398409174978384a084909830807387a187a3a073a471a371a051))).map Grid.toRows)
private def box27686_27_gram1557_run0 : Option (Grid 12) := box27686_27_gram1557_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1557_run0_eq : (box27686_27_gram1556_left.bind (run row27686Orientation.signs 32 0x52b6b2655273b56275a1b281534121803270b19843a782a7b597b197a487a38771949174819397838273527391738173807387a175a154a1b78170819571a471973187317194b184917481939783b1839173817387a175a132709840b3987194709491748193978391738173807387a14081847184909840b7949174819397839173807387a191748193978387a184a184a084909174819397839173807387a191748193978387a1917481939783917398409174978384a084909830807387a187a3a073a471a371a051)) = box27686_27_gram1557_run0 := by decide +kernel

private def box27686_27_gram1557_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1557_run0.bind (run row27686Orientation.signs 32 0x52b6b2655273b56275a1b281534121803270b19843a782a7b597b197a487a38771949174819397838273527391738173807387a175a154a1b78170819571a471973187317194b184917481939783b1839173817387a175a132709840b3987194709491748193978391738173807387a14081847184909840b7949174819397839173807387a191748193))).map Grid.toRows)
private def box27686_27_gram1557_run32 : Option (Grid 12) := box27686_27_gram1557_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1557_run32_eq : (box27686_27_gram1557_run0.bind (run row27686Orientation.signs 32 0x52b6b2655273b56275a1b281534121803270b19843a782a7b597b197a487a38771949174819397838273527391738173807387a175a154a1b78170819571a471973187317194b184917481939783b1839173817387a175a132709840b3987194709491748193978391738173807387a14081847184909840b7949174819397839173807387a191748193)) = box27686_27_gram1557_run32 := by decide +kernel

private def box27686_27_gram1557_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1557_run32.bind (run row27686Orientation.signs 32 0x52b6b2655273b56275a1b281534121803270b19843a782a7b597b197a487a38771949174819397838273527391738173807387a175a154a1b78170819571a471973187317194b1849174))).map Grid.toRows)
private def box27686_27_gram1557_run64 : Option (Grid 12) := box27686_27_gram1557_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1557_run64_eq : (box27686_27_gram1557_run32.bind (run row27686Orientation.signs 32 0x52b6b2655273b56275a1b281534121803270b19843a782a7b597b197a487a38771949174819397838273527391738173807387a175a154a1b78170819571a471973187317194b1849174)) = box27686_27_gram1557_run64 := by decide +kernel

private def box27686_27_gram1557_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1557_run64.bind (run row27686Orientation.signs 5 0x52b6b2655273b56275a1))).map Grid.toRows)
private def box27686_27_gram1557_run96 : Option (Grid 12) := box27686_27_gram1557_run96Rows.map Grid.ofRows
private theorem box27686_27_gram1557_run96_eq : (box27686_27_gram1557_run64.bind (run row27686Orientation.signs 5 0x52b6b2655273b56275a1)) = box27686_27_gram1557_run96 := by decide +kernel

private theorem box27686_27_gram1557_run : box27686_27_gram1556_left.bind (run row27686Orientation.signs 101 0x52b6b2655273b56275a1b281534121803270b19843a782a7b597b197a487a38771949174819397838273527391738173807387a175a154a1b78170819571a471973187317194b184917481939783b1839173817387a175a132709840b3987194709491748193978391738173807387a14081847184909840b7949174819397839173807387a191748193978387a184a184a084909174819397839173807387a191748193978387a1917481939783917398409174978384a084909830807387a187a3a073a471a371a051) = box27686_27_gram1557_run96 :=
  run_from_eq row27686Orientation.signs 32 69 0x52b6b2655273b56275a1b281534121803270b19843a782a7b597b197a487a38771949174819397838273527391738173807387a175a154a1b78170819571a471973187317194b184917481939783b1839173817387a175a132709840b3987194709491748193978391738173807387a14081847184909840b7949174819397839173807387a191748193978387a184a184a084909174819397839173807387a191748193978387a1917481939783917398409174978384a084909830807387a187a3a073a471a371a051 box27686_27_gram1557_run0_eq (run_from_eq row27686Orientation.signs 32 37 0x52b6b2655273b56275a1b281534121803270b19843a782a7b597b197a487a38771949174819397838273527391738173807387a175a154a1b78170819571a471973187317194b184917481939783b1839173817387a175a132709840b3987194709491748193978391738173807387a14081847184909840b7949174819397839173807387a191748193 box27686_27_gram1557_run32_eq (run_from_eq row27686Orientation.signs 32 5 0x52b6b2655273b56275a1b281534121803270b19843a782a7b597b197a487a38771949174819397838273527391738173807387a175a154a1b78170819571a471973187317194b1849174 box27686_27_gram1557_run64_eq (box27686_27_gram1557_run96_eq)))

def box27686_27_gram1557 : Tree 12 := .close 101 0x52b6b2655273b56275a1b281534121803270b19843a782a7b597b197a487a38771949174819397838273527391738173807387a175a154a1b78170819571a471973187317194b184917481939783b1839173817387a175a132709840b3987194709491748193978391738173807387a14081847184909840b7949174819397839173807387a191748193978387a184a184a084909174819397839173807387a191748193978387a1917481939783917398409174978384a084909830807387a187a3a073a471a371a051
private theorem box27686_27_gram1557_checked : box27686_27_gram1557.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1556_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1557_run (by decide +kernel)

private def box27686_27_gram1558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1556_right.bind (run row27686Orientation.signs 2 0xa051a941))).map Grid.toRows)
private def box27686_27_gram1558_run0 : Option (Grid 12) := box27686_27_gram1558_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1558_run0_eq : (box27686_27_gram1556_right.bind (run row27686Orientation.signs 2 0xa051a941)) = box27686_27_gram1558_run0 := by decide +kernel

private theorem box27686_27_gram1558_run : box27686_27_gram1556_right.bind (run row27686Orientation.signs 2 0xa051a941) = box27686_27_gram1558_run0 :=
  box27686_27_gram1558_run0_eq

private def box27686_27_gram1558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1558_run0 0 0 1 7 (-61789466856046) false).map Grid.toRows)
private def box27686_27_gram1558_left : Option (Grid 12) := box27686_27_gram1558_leftRows.map Grid.ofRows
private theorem box27686_27_gram1558_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1558_run0 0 0 1 7 (-61789466856046) false = box27686_27_gram1558_left := by decide +kernel

private def box27686_27_gram1558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1558_run0 0 0 1 7 (-61789466856046) true).map Grid.toRows)
private def box27686_27_gram1558_right : Option (Grid 12) := box27686_27_gram1558_rightRows.map Grid.ofRows
private theorem box27686_27_gram1558_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1558_run0 0 0 1 7 (-61789466856046) true = box27686_27_gram1558_right := by decide +kernel

private def box27686_27_gram1559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1558_left.bind (run row27686Orientation.signs 32 0x87a187318193917381739174978387a1819391749783917387a19840819391749783807387a198408493819398a084a0a940984084a787a380a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_27_gram1559_run0 : Option (Grid 12) := box27686_27_gram1559_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1559_run0_eq : (box27686_27_gram1558_left.bind (run row27686Orientation.signs 32 0x87a187318193917381739174978387a1819391749783917387a19840819391749783807387a198408493819398a084a0a940984084a787a380a3a0739143a471a37143717031)) = box27686_27_gram1559_run0 := by decide +kernel

private def box27686_27_gram1559_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1559_run0.bind (run row27686Orientation.signs 3 0x87a187318193))).map Grid.toRows)
private def box27686_27_gram1559_run32 : Option (Grid 12) := box27686_27_gram1559_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1559_run32_eq : (box27686_27_gram1559_run0.bind (run row27686Orientation.signs 3 0x87a187318193)) = box27686_27_gram1559_run32 := by decide +kernel

private theorem box27686_27_gram1559_run : box27686_27_gram1558_left.bind (run row27686Orientation.signs 35 0x87a187318193917381739174978387a1819391749783917387a19840819391749783807387a198408493819398a084a0a940984084a787a380a3a0739143a471a37143717031) = box27686_27_gram1559_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x87a187318193917381739174978387a1819391749783917387a19840819391749783807387a198408493819398a084a0a940984084a787a380a3a0739143a471a37143717031 box27686_27_gram1559_run0_eq (box27686_27_gram1559_run32_eq)

def box27686_27_gram1559 : Tree 12 := .close 35 0x87a187318193917381739174978387a1819391749783917387a19840819391749783807387a198408493819398a084a0a940984084a787a380a3a0739143a471a37143717031
private theorem box27686_27_gram1559_checked : box27686_27_gram1559.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1558_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1559_run (by decide +kernel)

private def box27686_27_gram1560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1558_right.bind (run row27686Orientation.signs 13 0x984084a08493807398a0a94087a380a3a07375a1a471a3717031))).map Grid.toRows)
private def box27686_27_gram1560_run0 : Option (Grid 12) := box27686_27_gram1560_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1560_run0_eq : (box27686_27_gram1558_right.bind (run row27686Orientation.signs 13 0x984084a08493807398a0a94087a380a3a07375a1a471a3717031)) = box27686_27_gram1560_run0 := by decide +kernel

private theorem box27686_27_gram1560_run : box27686_27_gram1558_right.bind (run row27686Orientation.signs 13 0x984084a08493807398a0a94087a380a3a07375a1a471a3717031) = box27686_27_gram1560_run0 :=
  box27686_27_gram1560_run0_eq

private def box27686_27_gram1560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1560_run0 0 0 3 7 (85303353836932) false).map Grid.toRows)
private def box27686_27_gram1560_left : Option (Grid 12) := box27686_27_gram1560_leftRows.map Grid.ofRows
private theorem box27686_27_gram1560_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1560_run0 0 0 3 7 (85303353836932) false = box27686_27_gram1560_left := by decide +kernel

private def box27686_27_gram1560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1560_run0 0 0 3 7 (85303353836932) true).map Grid.toRows)
private def box27686_27_gram1560_right : Option (Grid 12) := box27686_27_gram1560_rightRows.map Grid.ofRows
private theorem box27686_27_gram1560_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1560_run0 0 0 3 7 (85303353836932) true = box27686_27_gram1560_right := by decide +kernel

private def box27686_27_gram1561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1560_left.bind (run row27686Orientation.signs 32 0x81939174978387a181936372917497837653637287a181939174978387a181939174978387a181939174978387a1819321739143327043a7a371537143717031))).map Grid.toRows)
private def box27686_27_gram1561_run0 : Option (Grid 12) := box27686_27_gram1561_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1561_run0_eq : (box27686_27_gram1560_left.bind (run row27686Orientation.signs 32 0x81939174978387a181936372917497837653637287a181939174978387a181939174978387a181939174978387a1819321739143327043a7a371537143717031)) = box27686_27_gram1561_run0 := by decide +kernel

private theorem box27686_27_gram1561_run : box27686_27_gram1560_left.bind (run row27686Orientation.signs 32 0x81939174978387a181936372917497837653637287a181939174978387a181939174978387a181939174978387a1819321739143327043a7a371537143717031) = box27686_27_gram1561_run0 :=
  box27686_27_gram1561_run0_eq

private def box27686_27_gram1561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1561_run0 0 0 1 10 (112947225877595) false).map Grid.toRows)
private def box27686_27_gram1561_left : Option (Grid 12) := box27686_27_gram1561_leftRows.map Grid.ofRows
private theorem box27686_27_gram1561_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1561_run0 0 0 1 10 (112947225877595) false = box27686_27_gram1561_left := by decide +kernel

private def box27686_27_gram1561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1561_run0 0 0 1 10 (112947225877595) true).map Grid.toRows)
private def box27686_27_gram1561_right : Option (Grid 12) := box27686_27_gram1561_rightRows.map Grid.ofRows
private theorem box27686_27_gram1561_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1561_run0 0 0 1 10 (112947225877595) true = box27686_27_gram1561_right := by decide +kernel

private def box27686_27_gram1562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1561_left.bind (run row27686Orientation.signs 32 0x86b996b898b696758675857387a185a196719571857186217621984061a5849381939173a6537653635284715371973190314031917497838273527387a175a1a371))).map Grid.toRows)
private def box27686_27_gram1562_run0 : Option (Grid 12) := box27686_27_gram1562_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1562_run0_eq : (box27686_27_gram1561_left.bind (run row27686Orientation.signs 32 0x86b996b898b696758675857387a185a196719571857186217621984061a5849381939173a6537653635284715371973190314031917497838273527387a175a1a371)) = box27686_27_gram1562_run0 := by decide +kernel

private def box27686_27_gram1562_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1562_run0.bind (run row27686Orientation.signs 1 0x86b9))).map Grid.toRows)
private def box27686_27_gram1562_run32 : Option (Grid 12) := box27686_27_gram1562_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1562_run32_eq : (box27686_27_gram1562_run0.bind (run row27686Orientation.signs 1 0x86b9)) = box27686_27_gram1562_run32 := by decide +kernel

private theorem box27686_27_gram1562_run : box27686_27_gram1561_left.bind (run row27686Orientation.signs 33 0x86b996b898b696758675857387a185a196719571857186217621984061a5849381939173a6537653635284715371973190314031917497838273527387a175a1a371) = box27686_27_gram1562_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x86b996b898b696758675857387a185a196719571857186217621984061a5849381939173a6537653635284715371973190314031917497838273527387a175a1a371 box27686_27_gram1562_run0_eq (box27686_27_gram1562_run32_eq)

def box27686_27_gram1562 : Tree 12 := .close 33 0x86b996b898b696758675857387a185a196719571857186217621984061a5849381939173a6537653635284715371973190314031917497838273527387a175a1a371
private theorem box27686_27_gram1562_checked : box27686_27_gram1562.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1561_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1562_run (by decide +kernel)

private def box27686_27_gram1563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1561_right.bind (run row27686Orientation.signs 26 0x98b69671867197317621984096b861759174978384a186217621984061a58493a653765363525371403182735273807387a175a1))).map Grid.toRows)
private def box27686_27_gram1563_run0 : Option (Grid 12) := box27686_27_gram1563_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1563_run0_eq : (box27686_27_gram1561_right.bind (run row27686Orientation.signs 26 0x98b69671867197317621984096b861759174978384a186217621984061a58493a653765363525371403182735273807387a175a1)) = box27686_27_gram1563_run0 := by decide +kernel

private theorem box27686_27_gram1563_run : box27686_27_gram1561_right.bind (run row27686Orientation.signs 26 0x98b69671867197317621984096b861759174978384a186217621984061a58493a653765363525371403182735273807387a175a1) = box27686_27_gram1563_run0 :=
  box27686_27_gram1563_run0_eq

def box27686_27_gram1563 : Tree 12 := .close 26 0x98b69671867197317621984096b861759174978384a186217621984061a58493a653765363525371403182735273807387a175a1
private theorem box27686_27_gram1563_checked : box27686_27_gram1563.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1561_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1563_run (by decide +kernel)

def box27686_27_gram1561 : Tree 12 := .split 32 0x81939174978387a181936372917497837653637287a181939174978387a181939174978387a181939174978387a1819321739143327043a7a371537143717031 1 10 (112947225877595) box27686_27_gram1562 box27686_27_gram1563
private theorem box27686_27_gram1561_checked : box27686_27_gram1561.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1560_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1561_run box27686_27_gram1561_left_eq box27686_27_gram1561_right_eq box27686_27_gram1562_checked box27686_27_gram1563_checked

private def box27686_27_gram1564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1560_right.bind (run row27686Orientation.signs 12 0x8193217391436372327043a776536372a371537143717031))).map Grid.toRows)
private def box27686_27_gram1564_run0 : Option (Grid 12) := box27686_27_gram1564_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1564_run0_eq : (box27686_27_gram1560_right.bind (run row27686Orientation.signs 12 0x8193217391436372327043a776536372a371537143717031)) = box27686_27_gram1564_run0 := by decide +kernel

private theorem box27686_27_gram1564_run : box27686_27_gram1560_right.bind (run row27686Orientation.signs 12 0x8193217391436372327043a776536372a371537143717031) = box27686_27_gram1564_run0 :=
  box27686_27_gram1564_run0_eq

private def box27686_27_gram1564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1564_run0 0 0 1 10 (112947225877595) false).map Grid.toRows)
private def box27686_27_gram1564_left : Option (Grid 12) := box27686_27_gram1564_leftRows.map Grid.ofRows
private theorem box27686_27_gram1564_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1564_run0 0 0 1 10 (112947225877595) false = box27686_27_gram1564_left := by decide +kernel

private def box27686_27_gram1564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1564_run0 0 0 1 10 (112947225877595) true).map Grid.toRows)
private def box27686_27_gram1564_right : Option (Grid 12) := box27686_27_gram1564_rightRows.map Grid.ofRows
private theorem box27686_27_gram1564_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1564_run0 0 0 1 10 (112947225877595) true = box27686_27_gram1564_right := by decide +kernel

private def box27686_27_gram1565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1564_left.bind (run row27686Orientation.signs 32 0x21b66175b2657692b2819671762192a096b8b198b597b297b19761a591748193978391738173769287a1b781954197319031a621862192a082a021a0a940984096b861a5b1849174b7939783b183827381738073a653635287a184a1a08195718731903186219840b39884938193a273827352739173637261525371403132a09174a98397835273a07380737653984387a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram1565_run0 : Option (Grid 12) := box27686_27_gram1565_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1565_run0_eq : (box27686_27_gram1564_left.bind (run row27686Orientation.signs 32 0x21b66175b2657692b2819671762192a096b8b198b597b297b19761a591748193978391738173769287a1b781954197319031a621862192a082a021a0a940984096b861a5b1849174b7939783b183827381738073a653635287a184a1a08195718731903186219840b39884938193a273827352739173637261525371403132a09174a98397835273a07380737653984387a175a184a154a1a471a371)) = box27686_27_gram1565_run0 := by decide +kernel

private def box27686_27_gram1565_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1565_run0.bind (run row27686Orientation.signs 32 0x21b66175b2657692b2819671762192a096b8b198b597b297b19761a591748193978391738173769287a1b781954197319031a621862192a082a021a0a940984096b861a5b1849174b7939783b183827381738073a653635287a184a1))).map Grid.toRows)
private def box27686_27_gram1565_run32 : Option (Grid 12) := box27686_27_gram1565_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1565_run32_eq : (box27686_27_gram1565_run0.bind (run row27686Orientation.signs 32 0x21b66175b2657692b2819671762192a096b8b198b597b297b19761a591748193978391738173769287a1b781954197319031a621862192a082a021a0a940984096b861a5b1849174b7939783b183827381738073a653635287a184a1)) = box27686_27_gram1565_run32 := by decide +kernel

private def box27686_27_gram1565_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1565_run32.bind (run row27686Orientation.signs 14 0x21b66175b2657692b2819671762192a096b8b198b597b297b19761a5))).map Grid.toRows)
private def box27686_27_gram1565_run64 : Option (Grid 12) := box27686_27_gram1565_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1565_run64_eq : (box27686_27_gram1565_run32.bind (run row27686Orientation.signs 14 0x21b66175b2657692b2819671762192a096b8b198b597b297b19761a5)) = box27686_27_gram1565_run64 := by decide +kernel

private theorem box27686_27_gram1565_run : box27686_27_gram1564_left.bind (run row27686Orientation.signs 78 0x21b66175b2657692b2819671762192a096b8b198b597b297b19761a591748193978391738173769287a1b781954197319031a621862192a082a021a0a940984096b861a5b1849174b7939783b183827381738073a653635287a184a1a08195718731903186219840b39884938193a273827352739173637261525371403132a09174a98397835273a07380737653984387a175a184a154a1a471a371) = box27686_27_gram1565_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x21b66175b2657692b2819671762192a096b8b198b597b297b19761a591748193978391738173769287a1b781954197319031a621862192a082a021a0a940984096b861a5b1849174b7939783b183827381738073a653635287a184a1a08195718731903186219840b39884938193a273827352739173637261525371403132a09174a98397835273a07380737653984387a175a184a154a1a471a371 box27686_27_gram1565_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x21b66175b2657692b2819671762192a096b8b198b597b297b19761a591748193978391738173769287a1b781954197319031a621862192a082a021a0a940984096b861a5b1849174b7939783b183827381738073a653635287a184a1 box27686_27_gram1565_run32_eq (box27686_27_gram1565_run64_eq))

def box27686_27_gram1565 : Tree 12 := .close 78 0x21b66175b2657692b2819671762192a096b8b198b597b297b19761a591748193978391738173769287a1b781954197319031a621862192a082a021a0a940984096b861a5b1849174b7939783b183827381738073a653635287a184a1a08195718731903186219840b39884938193a273827352739173637261525371403132a09174a98397835273a07380737653984387a175a184a154a1a471a371
private theorem box27686_27_gram1565_checked : box27686_27_gram1565.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1564_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1565_run (by decide +kernel)

private def box27686_27_gram1566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1564_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759671762196b861a59571a621862121a0984061a59783857382738073a6537653635287a185a184a18571a05195419731503184938193a27352739143904363725371403132a043a7a073765375a154a1a471a371a051))).map Grid.toRows)
private def box27686_27_gram1566_run0 : Option (Grid 12) := box27686_27_gram1566_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1566_run0_eq : (box27686_27_gram1564_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759671762196b861a59571a621862121a0984061a59783857382738073a6537653635287a185a184a18571a05195419731503184938193a27352739143904363725371403132a043a7a073765375a154a1a471a371a051)) = box27686_27_gram1566_run0 := by decide +kernel

private def box27686_27_gram1566_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1566_run0.bind (run row27686Orientation.signs 16 0x86b996b898b6967586759671762196b861a59571a621862121a0984061a59783))).map Grid.toRows)
private def box27686_27_gram1566_run32 : Option (Grid 12) := box27686_27_gram1566_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1566_run32_eq : (box27686_27_gram1566_run0.bind (run row27686Orientation.signs 16 0x86b996b898b6967586759671762196b861a59571a621862121a0984061a59783)) = box27686_27_gram1566_run32 := by decide +kernel

private theorem box27686_27_gram1566_run : box27686_27_gram1564_right.bind (run row27686Orientation.signs 48 0x86b996b898b6967586759671762196b861a59571a621862121a0984061a59783857382738073a6537653635287a185a184a18571a05195419731503184938193a27352739143904363725371403132a043a7a073765375a154a1a471a371a051) = box27686_27_gram1566_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x86b996b898b6967586759671762196b861a59571a621862121a0984061a59783857382738073a6537653635287a185a184a18571a05195419731503184938193a27352739143904363725371403132a043a7a073765375a154a1a471a371a051 box27686_27_gram1566_run0_eq (box27686_27_gram1566_run32_eq)

def box27686_27_gram1566 : Tree 12 := .close 48 0x86b996b898b6967586759671762196b861a59571a621862121a0984061a59783857382738073a6537653635287a185a184a18571a05195419731503184938193a27352739143904363725371403132a043a7a073765375a154a1a471a371a051
private theorem box27686_27_gram1566_checked : box27686_27_gram1566.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1564_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1566_run (by decide +kernel)

def box27686_27_gram1564 : Tree 12 := .split 12 0x8193217391436372327043a776536372a371537143717031 1 10 (112947225877595) box27686_27_gram1565 box27686_27_gram1566
private theorem box27686_27_gram1564_checked : box27686_27_gram1564.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1560_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1564_run box27686_27_gram1564_left_eq box27686_27_gram1564_right_eq box27686_27_gram1565_checked box27686_27_gram1566_checked

def box27686_27_gram1560 : Tree 12 := .split 13 0x984084a08493807398a0a94087a380a3a07375a1a471a3717031 3 7 (85303353836932) box27686_27_gram1561 box27686_27_gram1564
private theorem box27686_27_gram1560_checked : box27686_27_gram1560.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1558_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1560_run box27686_27_gram1560_left_eq box27686_27_gram1560_right_eq box27686_27_gram1561_checked box27686_27_gram1564_checked

def box27686_27_gram1558 : Tree 12 := .split 2 0xa051a941 1 7 (-61789466856046) box27686_27_gram1559 box27686_27_gram1560
private theorem box27686_27_gram1558_checked : box27686_27_gram1558.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1556_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1558_run box27686_27_gram1558_left_eq box27686_27_gram1558_right_eq box27686_27_gram1559_checked box27686_27_gram1560_checked

def box27686_27_gram1556 : Tree 12 := .split 8 0x4031923050734371327043a7a3717031 1 10 (107299416468302) box27686_27_gram1557 box27686_27_gram1558
theorem box27686_27_gram1556_checked : box27686_27_gram1556.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1544_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1556_run box27686_27_gram1556_left_eq box27686_27_gram1556_right_eq box27686_27_gram1557_checked box27686_27_gram1558_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
