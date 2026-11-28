module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram1571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1557_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
private def box27686_20_gram1571_run0 : Option (Grid 12) := box27686_20_gram1571_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1571_run0_eq : (box27686_20_gram1557_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_20_gram1571_run0 := by decide +kernel

private theorem box27686_20_gram1571_run : box27686_20_gram1557_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_20_gram1571_run0 :=
  box27686_20_gram1571_run0_eq

private def box27686_20_gram1571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1571_run0 0 0 1 7 (-58767201607449) false).map Grid.toRows)
private def box27686_20_gram1571_left : Option (Grid 12) := box27686_20_gram1571_leftRows.map Grid.ofRows
private theorem box27686_20_gram1571_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1571_run0 0 0 1 7 (-58767201607449) false = box27686_20_gram1571_left := by decide +kernel

private def box27686_20_gram1571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1571_run0 0 0 1 7 (-58767201607449) true).map Grid.toRows)
private def box27686_20_gram1571_right : Option (Grid 12) := box27686_20_gram1571_rightRows.map Grid.ofRows
private theorem box27686_20_gram1571_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1571_run0 0 0 1 7 (-58767201607449) true = box27686_20_gram1571_right := by decide +kernel

private def box27686_20_gram1572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1571_left.bind (run row27686Orientation.signs 15 0x984084a080734031327084a787a3a0735073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_20_gram1572_run0 : Option (Grid 12) := box27686_20_gram1572_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1572_run0_eq : (box27686_20_gram1571_left.bind (run row27686Orientation.signs 15 0x984084a080734031327084a787a3a0735073914375a1a471a37143717031)) = box27686_20_gram1572_run0 := by decide +kernel

private theorem box27686_20_gram1572_run : box27686_20_gram1571_left.bind (run row27686Orientation.signs 15 0x984084a080734031327084a787a3a0735073914375a1a471a37143717031) = box27686_20_gram1572_run0 :=
  box27686_20_gram1572_run0_eq

private def box27686_20_gram1572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1572_run0 0 0 1 10 (127490167093844) false).map Grid.toRows)
private def box27686_20_gram1572_left : Option (Grid 12) := box27686_20_gram1572_leftRows.map Grid.ofRows
private theorem box27686_20_gram1572_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1572_run0 0 0 1 10 (127490167093844) false = box27686_20_gram1572_left := by decide +kernel

private def box27686_20_gram1572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1572_run0 0 0 1 10 (127490167093844) true).map Grid.toRows)
private def box27686_20_gram1572_right : Option (Grid 12) := box27686_20_gram1572_rightRows.map Grid.ofRows
private theorem box27686_20_gram1572_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1572_run0 0 0 1 10 (127490167093844) true = box27686_20_gram1572_right := by decide +kernel

private def box27686_20_gram1573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1572_left.bind (run row27686Orientation.signs 32 0xb1626152b281827187312180b19882a7b19752b6b265917481939783b2739173b781b5718741973184909840b398b19884a7b184917497838273807387a184a1b781a4818731903184909840b198b7938193b18391738471903184909840b39891749783807387a198408193917384a0917497838073984387a1a051503184a08493819352738073537198a0a94087a380a3a983a07375a1a471a371a051))).map Grid.toRows)
private def box27686_20_gram1573_run0 : Option (Grid 12) := box27686_20_gram1573_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1573_run0_eq : (box27686_20_gram1572_left.bind (run row27686Orientation.signs 32 0xb1626152b281827187312180b19882a7b19752b6b265917481939783b2739173b781b5718741973184909840b398b19884a7b184917497838273807387a184a1b781a4818731903184909840b198b7938193b18391738471903184909840b39891749783807387a198408193917384a0917497838073984387a1a051503184a08493819352738073537198a0a94087a380a3a983a07375a1a471a371a051)) = box27686_20_gram1573_run0 := by decide +kernel

private def box27686_20_gram1573_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1573_run0.bind (run row27686Orientation.signs 32 0xb1626152b281827187312180b19882a7b19752b6b265917481939783b2739173b781b5718741973184909840b398b19884a7b184917497838273807387a184a1b781a4818731903184909840b198b7938193b18391738471903184909840))).map Grid.toRows)
private def box27686_20_gram1573_run32 : Option (Grid 12) := box27686_20_gram1573_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1573_run32_eq : (box27686_20_gram1573_run0.bind (run row27686Orientation.signs 32 0xb1626152b281827187312180b19882a7b19752b6b265917481939783b2739173b781b5718741973184909840b398b19884a7b184917497838273807387a184a1b781a4818731903184909840b198b7938193b18391738471903184909840)) = box27686_20_gram1573_run32 := by decide +kernel

private def box27686_20_gram1573_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1573_run32.bind (run row27686Orientation.signs 15 0xb1626152b281827187312180b19882a7b19752b6b265917481939783b273))).map Grid.toRows)
private def box27686_20_gram1573_run64 : Option (Grid 12) := box27686_20_gram1573_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1573_run64_eq : (box27686_20_gram1573_run32.bind (run row27686Orientation.signs 15 0xb1626152b281827187312180b19882a7b19752b6b265917481939783b273)) = box27686_20_gram1573_run64 := by decide +kernel

private theorem box27686_20_gram1573_run : box27686_20_gram1572_left.bind (run row27686Orientation.signs 79 0xb1626152b281827187312180b19882a7b19752b6b265917481939783b2739173b781b5718741973184909840b398b19884a7b184917497838273807387a184a1b781a4818731903184909840b198b7938193b18391738471903184909840b39891749783807387a198408193917384a0917497838073984387a1a051503184a08493819352738073537198a0a94087a380a3a983a07375a1a471a371a051) = box27686_20_gram1573_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0xb1626152b281827187312180b19882a7b19752b6b265917481939783b2739173b781b5718741973184909840b398b19884a7b184917497838273807387a184a1b781a4818731903184909840b198b7938193b18391738471903184909840b39891749783807387a198408193917384a0917497838073984387a1a051503184a08493819352738073537198a0a94087a380a3a983a07375a1a471a371a051 box27686_20_gram1573_run0_eq (run_from_eq row27686Orientation.signs 32 15 0xb1626152b281827187312180b19882a7b19752b6b265917481939783b2739173b781b5718741973184909840b398b19884a7b184917497838273807387a184a1b781a4818731903184909840b198b7938193b18391738471903184909840 box27686_20_gram1573_run32_eq (box27686_20_gram1573_run64_eq))

def box27686_20_gram1573 : Tree 12 := .close 79 0xb1626152b281827187312180b19882a7b19752b6b265917481939783b2739173b781b5718741973184909840b398b19884a7b184917497838273807387a184a1b781a4818731903184909840b198b7938193b18391738471903184909840b39891749783807387a198408193917384a0917497838073984387a1a051503184a08493819352738073537198a0a94087a380a3a983a07375a1a471a371a051
private theorem box27686_20_gram1573_checked : box27686_20_gram1573.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1572_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1573_run (by decide +kernel)

private def box27686_20_gram1574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1572_right.bind (run row27686Orientation.signs 19 0x87a1984084938193a051503198a084a0a940807391435371403143a787a375a1a471a371a051))).map Grid.toRows)
private def box27686_20_gram1574_run0 : Option (Grid 12) := box27686_20_gram1574_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1574_run0_eq : (box27686_20_gram1572_right.bind (run row27686Orientation.signs 19 0x87a1984084938193a051503198a084a0a940807391435371403143a787a375a1a471a371a051)) = box27686_20_gram1574_run0 := by decide +kernel

private theorem box27686_20_gram1574_run : box27686_20_gram1572_right.bind (run row27686Orientation.signs 19 0x87a1984084938193a051503198a084a0a940807391435371403143a787a375a1a471a371a051) = box27686_20_gram1574_run0 :=
  box27686_20_gram1574_run0_eq

private def box27686_20_gram1574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1574_run0 0 0 3 7 (82927099768930) false).map Grid.toRows)
private def box27686_20_gram1574_left : Option (Grid 12) := box27686_20_gram1574_leftRows.map Grid.ofRows
private theorem box27686_20_gram1574_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1574_run0 0 0 3 7 (82927099768930) false = box27686_20_gram1574_left := by decide +kernel

private def box27686_20_gram1574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1574_run0 0 0 3 7 (82927099768930) true).map Grid.toRows)
private def box27686_20_gram1574_right : Option (Grid 12) := box27686_20_gram1574_rightRows.map Grid.ofRows
private theorem box27686_20_gram1574_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1574_run0 0 0 3 7 (82927099768930) true = box27686_20_gram1574_right := by decide +kernel

private def box27686_20_gram1575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1574_left.bind (run row27686Orientation.signs 32 0x862186b996b89675617596718621762161a5a6537692635296b8967263728621984082a792a39783827380737692615287a19571874184a092a0a9409740849381939783a2735273217380739143904387a1403132a0327043a78193a9839143a371537143717031))).map Grid.toRows)
private def box27686_20_gram1575_run0 : Option (Grid 12) := box27686_20_gram1575_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1575_run0_eq : (box27686_20_gram1574_left.bind (run row27686Orientation.signs 32 0x862186b996b89675617596718621762161a5a6537692635296b8967263728621984082a792a39783827380737692615287a19571874184a092a0a9409740849381939783a2735273217380739143904387a1403132a0327043a78193a9839143a371537143717031)) = box27686_20_gram1575_run0 := by decide +kernel

private def box27686_20_gram1575_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1575_run0.bind (run row27686Orientation.signs 20 0x862186b996b89675617596718621762161a5a6537692635296b8967263728621984082a792a39783))).map Grid.toRows)
private def box27686_20_gram1575_run32 : Option (Grid 12) := box27686_20_gram1575_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1575_run32_eq : (box27686_20_gram1575_run0.bind (run row27686Orientation.signs 20 0x862186b996b89675617596718621762161a5a6537692635296b8967263728621984082a792a39783)) = box27686_20_gram1575_run32 := by decide +kernel

private theorem box27686_20_gram1575_run : box27686_20_gram1574_left.bind (run row27686Orientation.signs 52 0x862186b996b89675617596718621762161a5a6537692635296b8967263728621984082a792a39783827380737692615287a19571874184a092a0a9409740849381939783a2735273217380739143904387a1403132a0327043a78193a9839143a371537143717031) = box27686_20_gram1575_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x862186b996b89675617596718621762161a5a6537692635296b8967263728621984082a792a39783827380737692615287a19571874184a092a0a9409740849381939783a2735273217380739143904387a1403132a0327043a78193a9839143a371537143717031 box27686_20_gram1575_run0_eq (box27686_20_gram1575_run32_eq)

def box27686_20_gram1575 : Tree 12 := .close 52 0x862186b996b89675617596718621762161a5a6537692635296b8967263728621984082a792a39783827380737692615287a19571874184a092a0a9409740849381939783a2735273217380739143904387a1403132a0327043a78193a9839143a371537143717031
private theorem box27686_20_gram1575_checked : box27686_20_gram1575.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1574_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1575_run (by decide +kernel)

private def box27686_20_gram1576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1574_right.bind (run row27686Orientation.signs 32 0x81b6b176b1756175b753b562b1626152b781b28186217621b19852b661a5b265b183a653769296726352b281b39882a7b597b1836372b781984096b8b398b184b7939783b1839843769295718741862184a092a0a9809740b398978382738073615287a1984084938193a2735273217380739143904387a1403184a0327043a732a78193a07380739143a371537143717031))).map Grid.toRows)
private def box27686_20_gram1576_run0 : Option (Grid 12) := box27686_20_gram1576_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1576_run0_eq : (box27686_20_gram1574_right.bind (run row27686Orientation.signs 32 0x81b6b176b1756175b753b562b1626152b781b28186217621b19852b661a5b265b183a653769296726352b281b39882a7b597b1836372b781984096b8b398b184b7939783b1839843769295718741862184a092a0a9809740b398978382738073615287a1984084938193a2735273217380739143904387a1403184a0327043a732a78193a07380739143a371537143717031)) = box27686_20_gram1576_run0 := by decide +kernel

private def box27686_20_gram1576_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1576_run0.bind (run row27686Orientation.signs 32 0x81b6b176b1756175b753b562b1626152b781b28186217621b19852b661a5b265b183a653769296726352b281b39882a7b597b1836372b781984096b8b398b184b7939783b1839843769295718741862184a0))).map Grid.toRows)
private def box27686_20_gram1576_run32 : Option (Grid 12) := box27686_20_gram1576_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1576_run32_eq : (box27686_20_gram1576_run0.bind (run row27686Orientation.signs 32 0x81b6b176b1756175b753b562b1626152b781b28186217621b19852b661a5b265b183a653769296726352b281b39882a7b597b1836372b781984096b8b398b184b7939783b1839843769295718741862184a0)) = box27686_20_gram1576_run32 := by decide +kernel

private def box27686_20_gram1576_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1576_run32.bind (run row27686Orientation.signs 9 0x81b6b176b1756175b753b562b1626152b781))).map Grid.toRows)
private def box27686_20_gram1576_run64 : Option (Grid 12) := box27686_20_gram1576_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1576_run64_eq : (box27686_20_gram1576_run32.bind (run row27686Orientation.signs 9 0x81b6b176b1756175b753b562b1626152b781)) = box27686_20_gram1576_run64 := by decide +kernel

private theorem box27686_20_gram1576_run : box27686_20_gram1574_right.bind (run row27686Orientation.signs 73 0x81b6b176b1756175b753b562b1626152b781b28186217621b19852b661a5b265b183a653769296726352b281b39882a7b597b1836372b781984096b8b398b184b7939783b1839843769295718741862184a092a0a9809740b398978382738073615287a1984084938193a2735273217380739143904387a1403184a0327043a732a78193a07380739143a371537143717031) = box27686_20_gram1576_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x81b6b176b1756175b753b562b1626152b781b28186217621b19852b661a5b265b183a653769296726352b281b39882a7b597b1836372b781984096b8b398b184b7939783b1839843769295718741862184a092a0a9809740b398978382738073615287a1984084938193a2735273217380739143904387a1403184a0327043a732a78193a07380739143a371537143717031 box27686_20_gram1576_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x81b6b176b1756175b753b562b1626152b781b28186217621b19852b661a5b265b183a653769296726352b281b39882a7b597b1836372b781984096b8b398b184b7939783b1839843769295718741862184a0 box27686_20_gram1576_run32_eq (box27686_20_gram1576_run64_eq))

def box27686_20_gram1576 : Tree 12 := .close 73 0x81b6b176b1756175b753b562b1626152b781b28186217621b19852b661a5b265b183a653769296726352b281b39882a7b597b1836372b781984096b8b398b184b7939783b1839843769295718741862184a092a0a9809740b398978382738073615287a1984084938193a2735273217380739143904387a1403184a0327043a732a78193a07380739143a371537143717031
private theorem box27686_20_gram1576_checked : box27686_20_gram1576.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1574_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1576_run (by decide +kernel)

def box27686_20_gram1574 : Tree 12 := .split 19 0x87a1984084938193a051503198a084a0a940807391435371403143a787a375a1a471a371a051 3 7 (82927099768930) box27686_20_gram1575 box27686_20_gram1576
private theorem box27686_20_gram1574_checked : box27686_20_gram1574.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1572_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1574_run box27686_20_gram1574_left_eq box27686_20_gram1574_right_eq box27686_20_gram1575_checked box27686_20_gram1576_checked

def box27686_20_gram1572 : Tree 12 := .split 15 0x984084a080734031327084a787a3a0735073914375a1a471a37143717031 1 10 (127490167093844) box27686_20_gram1573 box27686_20_gram1574
private theorem box27686_20_gram1572_checked : box27686_20_gram1572.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1571_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1572_run box27686_20_gram1572_left_eq box27686_20_gram1572_right_eq box27686_20_gram1573_checked box27686_20_gram1574_checked

private def box27686_20_gram1577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1571_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_20_gram1577_run0 : Option (Grid 12) := box27686_20_gram1577_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1577_run0_eq : (box27686_20_gram1571_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_20_gram1577_run0 := by decide +kernel

private theorem box27686_20_gram1577_run : box27686_20_gram1571_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_20_gram1577_run0 :=
  box27686_20_gram1577_run0_eq

private def box27686_20_gram1577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1577_run0 0 0 1 10 (127490167093844) false).map Grid.toRows)
private def box27686_20_gram1577_left : Option (Grid 12) := box27686_20_gram1577_leftRows.map Grid.ofRows
private theorem box27686_20_gram1577_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1577_run0 0 0 1 10 (127490167093844) false = box27686_20_gram1577_left := by decide +kernel

private def box27686_20_gram1577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1577_run0 0 0 1 10 (127490167093844) true).map Grid.toRows)
private def box27686_20_gram1577_right : Option (Grid 12) := box27686_20_gram1577_rightRows.map Grid.ofRows
private theorem box27686_20_gram1577_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1577_run0 0 0 1 10 (127490167093844) true = box27686_20_gram1577_right := by decide +kernel

private def box27686_20_gram1578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1577_left.bind (run row27686Orientation.signs 13 0x984084934031984084a743a787a380a3a07387a175a1a471a371))).map Grid.toRows)
private def box27686_20_gram1578_run0 : Option (Grid 12) := box27686_20_gram1578_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1578_run0_eq : (box27686_20_gram1577_left.bind (run row27686Orientation.signs 13 0x984084934031984084a743a787a380a3a07387a175a1a471a371)) = box27686_20_gram1578_run0 := by decide +kernel

private theorem box27686_20_gram1578_run : box27686_20_gram1577_left.bind (run row27686Orientation.signs 13 0x984084934031984084a743a787a380a3a07387a175a1a471a371) = box27686_20_gram1578_run0 :=
  box27686_20_gram1578_run0_eq

private def box27686_20_gram1578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1578_run0 0 0 3 7 (82927099768930) false).map Grid.toRows)
private def box27686_20_gram1578_left : Option (Grid 12) := box27686_20_gram1578_leftRows.map Grid.ofRows
private theorem box27686_20_gram1578_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1578_run0 0 0 3 7 (82927099768930) false = box27686_20_gram1578_left := by decide +kernel

private def box27686_20_gram1578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1578_run0 0 0 3 7 (82927099768930) true).map Grid.toRows)
private def box27686_20_gram1578_right : Option (Grid 12) := box27686_20_gram1578_rightRows.map Grid.ofRows
private theorem box27686_20_gram1578_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1578_run0 0 0 3 7 (82927099768930) true = box27686_20_gram1578_right := by decide +kernel

private def box27686_20_gram1579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1578_left.bind (run row27686Orientation.signs 32 0x409898b6967596718621762196b861a5a6218621984061a5a6537692635295718471978382738073637287a18193a273527321737692973184a092a03270a9409840a983a273a073807391439043a072a3715371437170313270))).map Grid.toRows)
private def box27686_20_gram1579_run0 : Option (Grid 12) := box27686_20_gram1579_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1579_run0_eq : (box27686_20_gram1578_left.bind (run row27686Orientation.signs 32 0x409898b6967596718621762196b861a5a6218621984061a5a6537692635295718471978382738073637287a18193a273527321737692973184a092a03270a9409840a983a273a073807391439043a072a3715371437170313270)) = box27686_20_gram1579_run0 := by decide +kernel

private def box27686_20_gram1579_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1579_run0.bind (run row27686Orientation.signs 13 0x409898b6967596718621762196b861a5a6218621984061a5a653))).map Grid.toRows)
private def box27686_20_gram1579_run32 : Option (Grid 12) := box27686_20_gram1579_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1579_run32_eq : (box27686_20_gram1579_run0.bind (run row27686Orientation.signs 13 0x409898b6967596718621762196b861a5a6218621984061a5a653)) = box27686_20_gram1579_run32 := by decide +kernel

private theorem box27686_20_gram1579_run : box27686_20_gram1578_left.bind (run row27686Orientation.signs 45 0x409898b6967596718621762196b861a5a6218621984061a5a6537692635295718471978382738073637287a18193a273527321737692973184a092a03270a9409840a983a273a073807391439043a072a3715371437170313270) = box27686_20_gram1579_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x409898b6967596718621762196b861a5a6218621984061a5a6537692635295718471978382738073637287a18193a273527321737692973184a092a03270a9409840a983a273a073807391439043a072a3715371437170313270 box27686_20_gram1579_run0_eq (box27686_20_gram1579_run32_eq)

def box27686_20_gram1579 : Tree 12 := .close 45 0x409898b6967596718621762196b861a5a6218621984061a5a6537692635295718471978382738073637287a18193a273527321737692973184a092a03270a9409840a983a273a073807391439043a072a3715371437170313270
private theorem box27686_20_gram1579_checked : box27686_20_gram1579.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1578_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1579_run (by decide +kernel)

private def box27686_20_gram1580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1578_right.bind (run row27686Orientation.signs 32 0x98b696718671762196b86175762161a57692a621862196b861a5a621862161a5a65363526372769292a0a94081939783a27382735273217398439143904387a19731403184a0327043a78193a983a07380739143a072a371537143717031))).map Grid.toRows)
private def box27686_20_gram1580_run0 : Option (Grid 12) := box27686_20_gram1580_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1580_run0_eq : (box27686_20_gram1578_right.bind (run row27686Orientation.signs 32 0x98b696718671762196b86175762161a57692a621862196b861a5a621862161a5a65363526372769292a0a94081939783a27382735273217398439143904387a19731403184a0327043a78193a983a07380739143a072a371537143717031)) = box27686_20_gram1580_run0 := by decide +kernel

private def box27686_20_gram1580_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1580_run0.bind (run row27686Orientation.signs 15 0x98b696718671762196b86175762161a57692a621862196b861a5a6218621))).map Grid.toRows)
private def box27686_20_gram1580_run32 : Option (Grid 12) := box27686_20_gram1580_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1580_run32_eq : (box27686_20_gram1580_run0.bind (run row27686Orientation.signs 15 0x98b696718671762196b86175762161a57692a621862196b861a5a6218621)) = box27686_20_gram1580_run32 := by decide +kernel

private theorem box27686_20_gram1580_run : box27686_20_gram1578_right.bind (run row27686Orientation.signs 47 0x98b696718671762196b86175762161a57692a621862196b861a5a621862161a5a65363526372769292a0a94081939783a27382735273217398439143904387a19731403184a0327043a78193a983a07380739143a072a371537143717031) = box27686_20_gram1580_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x98b696718671762196b86175762161a57692a621862196b861a5a621862161a5a65363526372769292a0a94081939783a27382735273217398439143904387a19731403184a0327043a78193a983a07380739143a072a371537143717031 box27686_20_gram1580_run0_eq (box27686_20_gram1580_run32_eq)

def box27686_20_gram1580 : Tree 12 := .close 47 0x98b696718671762196b86175762161a57692a621862196b861a5a621862161a5a65363526372769292a0a94081939783a27382735273217398439143904387a19731403184a0327043a78193a983a07380739143a072a371537143717031
private theorem box27686_20_gram1580_checked : box27686_20_gram1580.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1578_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1580_run (by decide +kernel)

def box27686_20_gram1578 : Tree 12 := .split 13 0x984084934031984084a743a787a380a3a07387a175a1a471a371 3 7 (82927099768930) box27686_20_gram1579 box27686_20_gram1580
private theorem box27686_20_gram1578_checked : box27686_20_gram1578.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1577_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1578_run box27686_20_gram1578_left_eq box27686_20_gram1578_right_eq box27686_20_gram1579_checked box27686_20_gram1580_checked

private def box27686_20_gram1581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1577_right.bind (run row27686Orientation.signs 14 0x84a0a0515031807350735341403184a743a787a375a154a1a471a371))).map Grid.toRows)
private def box27686_20_gram1581_run0 : Option (Grid 12) := box27686_20_gram1581_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1581_run0_eq : (box27686_20_gram1577_right.bind (run row27686Orientation.signs 14 0x84a0a0515031807350735341403184a743a787a375a154a1a471a371)) = box27686_20_gram1581_run0 := by decide +kernel

private theorem box27686_20_gram1581_run : box27686_20_gram1577_right.bind (run row27686Orientation.signs 14 0x84a0a0515031807350735341403184a743a787a375a154a1a471a371) = box27686_20_gram1581_run0 :=
  box27686_20_gram1581_run0_eq

private def box27686_20_gram1581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1581_run0 0 0 3 7 (82927099768930) false).map Grid.toRows)
private def box27686_20_gram1581_left : Option (Grid 12) := box27686_20_gram1581_leftRows.map Grid.ofRows
private theorem box27686_20_gram1581_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1581_run0 0 0 3 7 (82927099768930) false = box27686_20_gram1581_left := by decide +kernel

private def box27686_20_gram1581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1581_run0 0 0 3 7 (82927099768930) true).map Grid.toRows)
private def box27686_20_gram1581_right : Option (Grid 12) := box27686_20_gram1581_rightRows.map Grid.ofRows
private theorem box27686_20_gram1581_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1581_run0 0 0 3 7 (82927099768930) true = box27686_20_gram1581_right := by decide +kernel

private def box27686_20_gram1582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1581_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637596718621762196b861a57692a6218621984082a761a5a653635287a19571973184a092a0a94084938193a2738273527321738073914390436372a051503140313270984043a732a787a376536372a072a371537143717031))).map Grid.toRows)
private def box27686_20_gram1582_run0 : Option (Grid 12) := box27686_20_gram1582_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1582_run0_eq : (box27686_20_gram1581_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637596718621762196b861a57692a6218621984082a761a5a653635287a19571973184a092a0a94084938193a2738273527321738073914390436372a051503140313270984043a732a787a376536372a072a371537143717031)) = box27686_20_gram1582_run0 := by decide +kernel

private def box27686_20_gram1582_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1582_run0.bind (run row27686Orientation.signs 18 0x63b996b8b39898b69675637596718621762196b861a57692a6218621984082a761a5a653))).map Grid.toRows)
private def box27686_20_gram1582_run32 : Option (Grid 12) := box27686_20_gram1582_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1582_run32_eq : (box27686_20_gram1582_run0.bind (run row27686Orientation.signs 18 0x63b996b8b39898b69675637596718621762196b861a57692a6218621984082a761a5a653)) = box27686_20_gram1582_run32 := by decide +kernel

private theorem box27686_20_gram1582_run : box27686_20_gram1581_left.bind (run row27686Orientation.signs 50 0x63b996b8b39898b69675637596718621762196b861a57692a6218621984082a761a5a653635287a19571973184a092a0a94084938193a2738273527321738073914390436372a051503140313270984043a732a787a376536372a072a371537143717031) = box27686_20_gram1582_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x63b996b8b39898b69675637596718621762196b861a57692a6218621984082a761a5a653635287a19571973184a092a0a94084938193a2738273527321738073914390436372a051503140313270984043a732a787a376536372a072a371537143717031 box27686_20_gram1582_run0_eq (box27686_20_gram1582_run32_eq)

def box27686_20_gram1582 : Tree 12 := .close 50 0x63b996b8b39898b69675637596718621762196b861a57692a6218621984082a761a5a653635287a19571973184a092a0a94084938193a2738273527321738073914390436372a051503140313270984043a732a787a376536372a072a371537143717031
private theorem box27686_20_gram1582_checked : box27686_20_gram1582.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1581_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1582_run (by decide +kernel)

private def box27686_20_gram1583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1581_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b89675617586217621984061a582738073a6537653635287a19571973184a02130849381935273807391436372a051503140313270984043a732a787a38073a072a37153717031))).map Grid.toRows)
private def box27686_20_gram1583_run0 : Option (Grid 12) := box27686_20_gram1583_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1583_run0_eq : (box27686_20_gram1581_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b89675617586217621984061a582738073a6537653635287a19571973184a02130849381935273807391436372a051503140313270984043a732a787a38073a072a37153717031)) = box27686_20_gram1583_run0 := by decide +kernel

private def box27686_20_gram1583_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1583_run0.bind (run row27686Orientation.signs 8 0x70627681608186b996b8967561758621))).map Grid.toRows)
private def box27686_20_gram1583_run32 : Option (Grid 12) := box27686_20_gram1583_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1583_run32_eq : (box27686_20_gram1583_run0.bind (run row27686Orientation.signs 8 0x70627681608186b996b8967561758621)) = box27686_20_gram1583_run32 := by decide +kernel

private theorem box27686_20_gram1583_run : box27686_20_gram1581_right.bind (run row27686Orientation.signs 40 0x70627681608186b996b89675617586217621984061a582738073a6537653635287a19571973184a02130849381935273807391436372a051503140313270984043a732a787a38073a072a37153717031) = box27686_20_gram1583_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x70627681608186b996b89675617586217621984061a582738073a6537653635287a19571973184a02130849381935273807391436372a051503140313270984043a732a787a38073a072a37153717031 box27686_20_gram1583_run0_eq (box27686_20_gram1583_run32_eq)

def box27686_20_gram1583 : Tree 12 := .close 40 0x70627681608186b996b89675617586217621984061a582738073a6537653635287a19571973184a02130849381935273807391436372a051503140313270984043a732a787a38073a072a37153717031
private theorem box27686_20_gram1583_checked : box27686_20_gram1583.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1581_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1583_run (by decide +kernel)

def box27686_20_gram1581 : Tree 12 := .split 14 0x84a0a0515031807350735341403184a743a787a375a154a1a471a371 3 7 (82927099768930) box27686_20_gram1582 box27686_20_gram1583
private theorem box27686_20_gram1581_checked : box27686_20_gram1581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1577_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1581_run box27686_20_gram1581_left_eq box27686_20_gram1581_right_eq box27686_20_gram1582_checked box27686_20_gram1583_checked

def box27686_20_gram1577 : Tree 12 := .split 1 0x7031 1 10 (127490167093844) box27686_20_gram1578 box27686_20_gram1581
private theorem box27686_20_gram1577_checked : box27686_20_gram1577.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1571_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1577_run box27686_20_gram1577_left_eq box27686_20_gram1577_right_eq box27686_20_gram1578_checked box27686_20_gram1581_checked

def box27686_20_gram1571 : Tree 12 := .split 3 0x923032707031 1 7 (-58767201607449) box27686_20_gram1572 box27686_20_gram1577
theorem box27686_20_gram1571_checked : box27686_20_gram1571.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1557_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1571_run box27686_20_gram1571_left_eq box27686_20_gram1571_right_eq box27686_20_gram1572_checked box27686_20_gram1577_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
