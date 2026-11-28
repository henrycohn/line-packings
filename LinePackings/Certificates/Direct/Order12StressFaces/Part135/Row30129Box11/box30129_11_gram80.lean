module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box11.Bounds

/-! # Gram checks for row 30129 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_11_gram80_run : box30129_11_gram64_right.bind (run row30129Orientation.signs 0 0x0) = box30129_11_gram64_right :=
  run_from_zero row30129Orientation.signs 0 box30129_11_gram64_right

private def box30129_11_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram64_right 0 0 4 5 (73370335857619) false).map Grid.toRows)
private def box30129_11_gram80_left : Option (Grid 12) := box30129_11_gram80_leftRows.map Grid.ofRows
private theorem box30129_11_gram80_left_eq : splitChild? row30129Orientation.signs box30129_11_gram64_right 0 0 4 5 (73370335857619) false = box30129_11_gram80_left := by decide +kernel

private def box30129_11_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram64_right 0 0 4 5 (73370335857619) true).map Grid.toRows)
private def box30129_11_gram80_right : Option (Grid 12) := box30129_11_gram80_rightRows.map Grid.ofRows
private theorem box30129_11_gram80_right_eq : splitChild? row30129Orientation.signs box30129_11_gram64_right 0 0 4 5 (73370335857619) true = box30129_11_gram80_right := by decide +kernel

private def box30129_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram80_left.bind (run row30129Orientation.signs 13 0xb784b754875474b9b487b784b75487545491b495b48575949154))).map Grid.toRows)
private def box30129_11_gram81_run0 : Option (Grid 12) := box30129_11_gram81_run0Rows.map Grid.ofRows
private theorem box30129_11_gram81_run0_eq : (box30129_11_gram80_left.bind (run row30129Orientation.signs 13 0xb784b754875474b9b487b784b75487545491b495b48575949154)) = box30129_11_gram81_run0 := by decide +kernel

private theorem box30129_11_gram81_run : box30129_11_gram80_left.bind (run row30129Orientation.signs 13 0xb784b754875474b9b487b784b75487545491b495b48575949154) = box30129_11_gram81_run0 :=
  box30129_11_gram81_run0_eq

def box30129_11_gram81 : Tree 12 := .close 13 0xb784b754875474b9b487b784b75487545491b495b48575949154
private theorem box30129_11_gram81_checked : box30129_11_gram81.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram80_left = true :=
  Tree.checkToFrom_close_eq box30129_11_gram81_run (by decide +kernel)

private def box30129_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram80_right.bind (run row30129Orientation.signs 2 0xb4859154))).map Grid.toRows)
private def box30129_11_gram82_run0 : Option (Grid 12) := box30129_11_gram82_run0Rows.map Grid.ofRows
private theorem box30129_11_gram82_run0_eq : (box30129_11_gram80_right.bind (run row30129Orientation.signs 2 0xb4859154)) = box30129_11_gram82_run0 := by decide +kernel

private theorem box30129_11_gram82_run : box30129_11_gram80_right.bind (run row30129Orientation.signs 2 0xb4859154) = box30129_11_gram82_run0 :=
  box30129_11_gram82_run0_eq

private def box30129_11_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram82_run0 0 0 2 8 (-102297059168270) false).map Grid.toRows)
private def box30129_11_gram82_left : Option (Grid 12) := box30129_11_gram82_leftRows.map Grid.ofRows
private theorem box30129_11_gram82_left_eq : splitChild? row30129Orientation.signs box30129_11_gram82_run0 0 0 2 8 (-102297059168270) false = box30129_11_gram82_left := by decide +kernel

private def box30129_11_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram82_run0 0 0 2 8 (-102297059168270) true).map Grid.toRows)
private def box30129_11_gram82_right : Option (Grid 12) := box30129_11_gram82_rightRows.map Grid.ofRows
private theorem box30129_11_gram82_right_eq : splitChild? row30129Orientation.signs box30129_11_gram82_run0 0 0 2 8 (-102297059168270) true = box30129_11_gram82_right := by decide +kernel

private def box30129_11_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram82_left.bind (run row30129Orientation.signs 7 0x86b5658242b886b5b26565828652))).map Grid.toRows)
private def box30129_11_gram83_run0 : Option (Grid 12) := box30129_11_gram83_run0Rows.map Grid.ofRows
private theorem box30129_11_gram83_run0_eq : (box30129_11_gram82_left.bind (run row30129Orientation.signs 7 0x86b5658242b886b5b26565828652)) = box30129_11_gram83_run0 := by decide +kernel

private theorem box30129_11_gram83_run : box30129_11_gram82_left.bind (run row30129Orientation.signs 7 0x86b5658242b886b5b26565828652) = box30129_11_gram83_run0 :=
  box30129_11_gram83_run0_eq

private def box30129_11_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram83_run0 0 0 5 8 (-55445285149240) false).map Grid.toRows)
private def box30129_11_gram83_left : Option (Grid 12) := box30129_11_gram83_leftRows.map Grid.ofRows
private theorem box30129_11_gram83_left_eq : splitChild? row30129Orientation.signs box30129_11_gram83_run0 0 0 5 8 (-55445285149240) false = box30129_11_gram83_left := by decide +kernel

private def box30129_11_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram83_run0 0 0 5 8 (-55445285149240) true).map Grid.toRows)
private def box30129_11_gram83_right : Option (Grid 12) := box30129_11_gram83_rightRows.map Grid.ofRows
private theorem box30129_11_gram83_right_eq : splitChild? row30129Orientation.signs box30129_11_gram83_run0 0 0 5 8 (-55445285149240) true = box30129_11_gram83_right := by decide +kernel

private def box30129_11_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram83_left.bind (run row30129Orientation.signs 16 0x86b52194658242b886b5b265658286b5658286b56582425186b5b485b2856582))).map Grid.toRows)
private def box30129_11_gram84_run0 : Option (Grid 12) := box30129_11_gram84_run0Rows.map Grid.ofRows
private theorem box30129_11_gram84_run0_eq : (box30129_11_gram83_left.bind (run row30129Orientation.signs 16 0x86b52194658242b886b5b265658286b5658286b56582425186b5b485b2856582)) = box30129_11_gram84_run0 := by decide +kernel

private theorem box30129_11_gram84_run : box30129_11_gram83_left.bind (run row30129Orientation.signs 16 0x86b52194658242b886b5b265658286b5658286b56582425186b5b485b2856582) = box30129_11_gram84_run0 :=
  box30129_11_gram84_run0_eq

private def box30129_11_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram84_run0 0 0 4 5 (95243459325047) false).map Grid.toRows)
private def box30129_11_gram84_left : Option (Grid 12) := box30129_11_gram84_leftRows.map Grid.ofRows
private theorem box30129_11_gram84_left_eq : splitChild? row30129Orientation.signs box30129_11_gram84_run0 0 0 4 5 (95243459325047) false = box30129_11_gram84_left := by decide +kernel

private def box30129_11_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram84_run0 0 0 4 5 (95243459325047) true).map Grid.toRows)
private def box30129_11_gram84_right : Option (Grid 12) := box30129_11_gram84_rightRows.map Grid.ofRows
private theorem box30129_11_gram84_right_eq : splitChild? row30129Orientation.signs box30129_11_gram84_run0 0 0 4 5 (95243459325047) true = box30129_11_gram84_right := by decide +kernel

private def box30129_11_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram84_left.bind (run row30129Orientation.signs 25 0x528482545482854242b8b265825465828652854242b8b49886b5b485b265b294825465828652984285424285985482544251))).map Grid.toRows)
private def box30129_11_gram85_run0 : Option (Grid 12) := box30129_11_gram85_run0Rows.map Grid.ofRows
private theorem box30129_11_gram85_run0_eq : (box30129_11_gram84_left.bind (run row30129Orientation.signs 25 0x528482545482854242b8b265825465828652854242b8b49886b5b485b265b294825465828652984285424285985482544251)) = box30129_11_gram85_run0 := by decide +kernel

private theorem box30129_11_gram85_run : box30129_11_gram84_left.bind (run row30129Orientation.signs 25 0x528482545482854242b8b265825465828652854242b8b49886b5b485b265b294825465828652984285424285985482544251) = box30129_11_gram85_run0 :=
  box30129_11_gram85_run0_eq

def box30129_11_gram85 : Tree 12 := .close 25 0x528482545482854242b8b265825465828652854242b8b49886b5b485b265b294825465828652984285424285985482544251
private theorem box30129_11_gram85_checked : box30129_11_gram85.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram84_left = true :=
  Tree.checkToFrom_close_eq box30129_11_gram85_run (by decide +kernel)

private def box30129_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram84_right.bind (run row30129Orientation.signs 32 0xb65165416420b120612064b560b5b265b194b0546582b482b062406260524052504250b186b5b265b054b562b0624062b052605250424051504164b864b5b194b284b4824062605250424051502164b842b8b49864b5b2652194984264b842b886b5b4859854915465824251))).map Grid.toRows)
private def box30129_11_gram86_run0 : Option (Grid 12) := box30129_11_gram86_run0Rows.map Grid.ofRows
private theorem box30129_11_gram86_run0_eq : (box30129_11_gram84_right.bind (run row30129Orientation.signs 32 0xb65165416420b120612064b560b5b265b194b0546582b482b062406260524052504250b186b5b265b054b562b0624062b052605250424051504164b864b5b194b284b4824062605250424051502164b842b8b49864b5b2652194984264b842b886b5b4859854915465824251)) = box30129_11_gram86_run0 := by decide +kernel

private def box30129_11_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram86_run0.bind (run row30129Orientation.signs 22 0xb65165416420b120612064b560b5b265b194b0546582b482b062406260524052504250b186b5b265b054b562))).map Grid.toRows)
private def box30129_11_gram86_run32 : Option (Grid 12) := box30129_11_gram86_run32Rows.map Grid.ofRows
private theorem box30129_11_gram86_run32_eq : (box30129_11_gram86_run0.bind (run row30129Orientation.signs 22 0xb65165416420b120612064b560b5b265b194b0546582b482b062406260524052504250b186b5b265b054b562)) = box30129_11_gram86_run32 := by decide +kernel

private theorem box30129_11_gram86_run : box30129_11_gram84_right.bind (run row30129Orientation.signs 54 0xb65165416420b120612064b560b5b265b194b0546582b482b062406260524052504250b186b5b265b054b562b0624062b052605250424051504164b864b5b194b284b4824062605250424051502164b842b8b49864b5b2652194984264b842b886b5b4859854915465824251) = box30129_11_gram86_run32 :=
  run_from_eq row30129Orientation.signs 32 22 0xb65165416420b120612064b560b5b265b194b0546582b482b062406260524052504250b186b5b265b054b562b0624062b052605250424051504164b864b5b194b284b4824062605250424051502164b842b8b49864b5b2652194984264b842b886b5b4859854915465824251 box30129_11_gram86_run0_eq (box30129_11_gram86_run32_eq)

def box30129_11_gram86 : Tree 12 := .close 54 0xb65165416420b120612064b560b5b265b194b0546582b482b062406260524052504250b186b5b265b054b562b0624062b052605250424051504164b864b5b194b284b4824062605250424051502164b842b8b49864b5b2652194984264b842b886b5b4859854915465824251
private theorem box30129_11_gram86_checked : box30129_11_gram86.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram84_right = true :=
  Tree.checkToFrom_close_eq box30129_11_gram86_run (by decide +kernel)

def box30129_11_gram84 : Tree 12 := .split 16 0x86b52194658242b886b5b265658286b5658286b56582425186b5b485b2856582 4 5 (95243459325047) box30129_11_gram85 box30129_11_gram86
private theorem box30129_11_gram84_checked : box30129_11_gram84.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram83_left = true :=
  Tree.checkToFrom_split_eq box30129_11_gram84_run box30129_11_gram84_left_eq box30129_11_gram84_right_eq box30129_11_gram85_checked box30129_11_gram86_checked

private def box30129_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram83_right.bind (run row30129Orientation.signs 32 0x86545461645164856185816581946142984186b5648598b4819421946582865281526152425142b8b48786b5b26598b42194b75465828652425164b842b886b5b485b2852194658286524251))).map Grid.toRows)
private def box30129_11_gram87_run0 : Option (Grid 12) := box30129_11_gram87_run0Rows.map Grid.ofRows
private theorem box30129_11_gram87_run0_eq : (box30129_11_gram83_right.bind (run row30129Orientation.signs 32 0x86545461645164856185816581946142984186b5648598b4819421946582865281526152425142b8b48786b5b26598b42194b75465828652425164b842b886b5b485b2852194658286524251)) = box30129_11_gram87_run0 := by decide +kernel

private def box30129_11_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram87_run0.bind (run row30129Orientation.signs 6 0x865454616451648561858165))).map Grid.toRows)
private def box30129_11_gram87_run32 : Option (Grid 12) := box30129_11_gram87_run32Rows.map Grid.ofRows
private theorem box30129_11_gram87_run32_eq : (box30129_11_gram87_run0.bind (run row30129Orientation.signs 6 0x865454616451648561858165)) = box30129_11_gram87_run32 := by decide +kernel

private theorem box30129_11_gram87_run : box30129_11_gram83_right.bind (run row30129Orientation.signs 38 0x86545461645164856185816581946142984186b5648598b4819421946582865281526152425142b8b48786b5b26598b42194b75465828652425164b842b886b5b485b2852194658286524251) = box30129_11_gram87_run32 :=
  run_from_eq row30129Orientation.signs 32 6 0x86545461645164856185816581946142984186b5648598b4819421946582865281526152425142b8b48786b5b26598b42194b75465828652425164b842b886b5b485b2852194658286524251 box30129_11_gram87_run0_eq (box30129_11_gram87_run32_eq)

def box30129_11_gram87 : Tree 12 := .close 38 0x86545461645164856185816581946142984186b5648598b4819421946582865281526152425142b8b48786b5b26598b42194b75465828652425164b842b886b5b485b2852194658286524251
private theorem box30129_11_gram87_checked : box30129_11_gram87.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram83_right = true :=
  Tree.checkToFrom_close_eq box30129_11_gram87_run (by decide +kernel)

def box30129_11_gram83 : Tree 12 := .split 7 0x86b5658242b886b5b26565828652 5 8 (-55445285149240) box30129_11_gram84 box30129_11_gram87
private theorem box30129_11_gram83_checked : box30129_11_gram83.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram82_left = true :=
  Tree.checkToFrom_split_eq box30129_11_gram83_run box30129_11_gram83_left_eq box30129_11_gram83_right_eq box30129_11_gram84_checked box30129_11_gram87_checked

private def box30129_11_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram82_right.bind (run row30129Orientation.signs 6 0x42512194425142b8b2656582))).map Grid.toRows)
private def box30129_11_gram88_run0 : Option (Grid 12) := box30129_11_gram88_run0Rows.map Grid.ofRows
private theorem box30129_11_gram88_run0_eq : (box30129_11_gram82_right.bind (run row30129Orientation.signs 6 0x42512194425142b8b2656582)) = box30129_11_gram88_run0 := by decide +kernel

private theorem box30129_11_gram88_run : box30129_11_gram82_right.bind (run row30129Orientation.signs 6 0x42512194425142b8b2656582) = box30129_11_gram88_run0 :=
  box30129_11_gram88_run0_eq

private def box30129_11_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram88_run0 0 0 5 8 (-55445285149240) false).map Grid.toRows)
private def box30129_11_gram88_left : Option (Grid 12) := box30129_11_gram88_leftRows.map Grid.ofRows
private theorem box30129_11_gram88_left_eq : splitChild? row30129Orientation.signs box30129_11_gram88_run0 0 0 5 8 (-55445285149240) false = box30129_11_gram88_left := by decide +kernel

private def box30129_11_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_11_gram88_run0 0 0 5 8 (-55445285149240) true).map Grid.toRows)
private def box30129_11_gram88_right : Option (Grid 12) := box30129_11_gram88_rightRows.map Grid.ofRows
private theorem box30129_11_gram88_right_eq : splitChild? row30129Orientation.signs box30129_11_gram88_run0 0 0 5 8 (-55445285149240) true = box30129_11_gram88_right := by decide +kernel

private def box30129_11_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram88_left.bind (run row30129Orientation.signs 32 0x621061b5b184816460b265826482b5628152b052864250b16451612061baa6b564b560b5ba85b265b284b18450b26582b562b062b0526052614250b1502142b886b564b581b5b265b1942194b284b1846582b562b0628152b05260325021321064b842b8b49881b5b285b1942194b28486b2b56298423120321042b8b4982194b2849842425142b8b4982194984242b886b5b485b2859852))).map Grid.toRows)
private def box30129_11_gram89_run0 : Option (Grid 12) := box30129_11_gram89_run0Rows.map Grid.ofRows
private theorem box30129_11_gram89_run0_eq : (box30129_11_gram88_left.bind (run row30129Orientation.signs 32 0x621061b5b184816460b265826482b5628152b052864250b16451612061baa6b564b560b5ba85b265b284b18450b26582b562b062b0526052614250b1502142b886b564b581b5b265b1942194b284b1846582b562b0628152b05260325021321064b842b8b49881b5b285b1942194b28486b2b56298423120321042b8b4982194b2849842425142b8b4982194984242b886b5b485b2859852)) = box30129_11_gram89_run0 := by decide +kernel

private def box30129_11_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram89_run0.bind (run row30129Orientation.signs 32 0x621061b5b184816460b265826482b5628152b052864250b16451612061baa6b564b560b5ba85b265b284b18450b26582b562b062b0526052614250b1502142b886b564b581b5b265b1942194b284b1846582b562b0628152))).map Grid.toRows)
private def box30129_11_gram89_run32 : Option (Grid 12) := box30129_11_gram89_run32Rows.map Grid.ofRows
private theorem box30129_11_gram89_run32_eq : (box30129_11_gram89_run0.bind (run row30129Orientation.signs 32 0x621061b5b184816460b265826482b5628152b052864250b16451612061baa6b564b560b5ba85b265b284b18450b26582b562b062b0526052614250b1502142b886b564b581b5b265b1942194b284b1846582b562b0628152)) = box30129_11_gram89_run32 := by decide +kernel

private def box30129_11_gram89_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram89_run32.bind (run row30129Orientation.signs 12 0x621061b5b184816460b265826482b5628152b052864250b1))).map Grid.toRows)
private def box30129_11_gram89_run64 : Option (Grid 12) := box30129_11_gram89_run64Rows.map Grid.ofRows
private theorem box30129_11_gram89_run64_eq : (box30129_11_gram89_run32.bind (run row30129Orientation.signs 12 0x621061b5b184816460b265826482b5628152b052864250b1)) = box30129_11_gram89_run64 := by decide +kernel

private theorem box30129_11_gram89_run : box30129_11_gram88_left.bind (run row30129Orientation.signs 76 0x621061b5b184816460b265826482b5628152b052864250b16451612061baa6b564b560b5ba85b265b284b18450b26582b562b062b0526052614250b1502142b886b564b581b5b265b1942194b284b1846582b562b0628152b05260325021321064b842b8b49881b5b285b1942194b28486b2b56298423120321042b8b4982194b2849842425142b8b4982194984242b886b5b485b2859852) = box30129_11_gram89_run64 :=
  run_from_eq row30129Orientation.signs 32 44 0x621061b5b184816460b265826482b5628152b052864250b16451612061baa6b564b560b5ba85b265b284b18450b26582b562b062b0526052614250b1502142b886b564b581b5b265b1942194b284b1846582b562b0628152b05260325021321064b842b8b49881b5b285b1942194b28486b2b56298423120321042b8b4982194b2849842425142b8b4982194984242b886b5b485b2859852 box30129_11_gram89_run0_eq (run_from_eq row30129Orientation.signs 32 12 0x621061b5b184816460b265826482b5628152b052864250b16451612061baa6b564b560b5ba85b265b284b18450b26582b562b062b0526052614250b1502142b886b564b581b5b265b1942194b284b1846582b562b0628152 box30129_11_gram89_run32_eq (box30129_11_gram89_run64_eq))

def box30129_11_gram89 : Tree 12 := .close 76 0x621061b5b184816460b265826482b5628152b052864250b16451612061baa6b564b560b5ba85b265b284b18450b26582b562b062b0526052614250b1502142b886b564b581b5b265b1942194b284b1846582b562b0628152b05260325021321064b842b8b49881b5b285b1942194b28486b2b56298423120321042b8b4982194b2849842425142b8b4982194984242b886b5b485b2859852
private theorem box30129_11_gram89_checked : box30129_11_gram89.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram88_left = true :=
  Tree.checkToFrom_close_eq box30129_11_gram89_run (by decide +kernel)

private def box30129_11_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_11_gram88_right.bind (run row30129Orientation.signs 20 0x918491548154548281528542425142b8b487b26598b42194b754658242b886b5b485b28565828652))).map Grid.toRows)
private def box30129_11_gram90_run0 : Option (Grid 12) := box30129_11_gram90_run0Rows.map Grid.ofRows
private theorem box30129_11_gram90_run0_eq : (box30129_11_gram88_right.bind (run row30129Orientation.signs 20 0x918491548154548281528542425142b8b487b26598b42194b754658242b886b5b485b28565828652)) = box30129_11_gram90_run0 := by decide +kernel

private theorem box30129_11_gram90_run : box30129_11_gram88_right.bind (run row30129Orientation.signs 20 0x918491548154548281528542425142b8b487b26598b42194b754658242b886b5b485b28565828652) = box30129_11_gram90_run0 :=
  box30129_11_gram90_run0_eq

def box30129_11_gram90 : Tree 12 := .close 20 0x918491548154548281528542425142b8b487b26598b42194b754658242b886b5b485b28565828652
private theorem box30129_11_gram90_checked : box30129_11_gram90.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram88_right = true :=
  Tree.checkToFrom_close_eq box30129_11_gram90_run (by decide +kernel)

def box30129_11_gram88 : Tree 12 := .split 6 0x42512194425142b8b2656582 5 8 (-55445285149240) box30129_11_gram89 box30129_11_gram90
private theorem box30129_11_gram88_checked : box30129_11_gram88.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram82_right = true :=
  Tree.checkToFrom_split_eq box30129_11_gram88_run box30129_11_gram88_left_eq box30129_11_gram88_right_eq box30129_11_gram89_checked box30129_11_gram90_checked

def box30129_11_gram82 : Tree 12 := .split 2 0xb4859154 2 8 (-102297059168270) box30129_11_gram83 box30129_11_gram88
private theorem box30129_11_gram82_checked : box30129_11_gram82.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram80_right = true :=
  Tree.checkToFrom_split_eq box30129_11_gram82_run box30129_11_gram82_left_eq box30129_11_gram82_right_eq box30129_11_gram83_checked box30129_11_gram88_checked

def box30129_11_gram80 : Tree 12 := .split 0 0x0 4 5 (73370335857619) box30129_11_gram81 box30129_11_gram82
theorem box30129_11_gram80_checked : box30129_11_gram80.checkToFrom row30129Orientation.signs (fun _ => false) box30129_11_gram64_right = true :=
  Tree.checkToFrom_split_eq box30129_11_gram80_run box30129_11_gram80_left_eq box30129_11_gram80_right_eq box30129_11_gram81_checked box30129_11_gram82_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
