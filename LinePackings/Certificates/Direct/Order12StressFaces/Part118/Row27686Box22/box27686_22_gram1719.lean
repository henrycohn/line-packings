module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram1719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1718_left.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_22_gram1719_run0 : Option (Grid 12) := box27686_22_gram1719_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1719_run0_eq : (box27686_22_gram1718_left.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_22_gram1719_run0 := by decide +kernel

private theorem box27686_22_gram1719_run : box27686_22_gram1718_left.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_22_gram1719_run0 :=
  box27686_22_gram1719_run0_eq

private def box27686_22_gram1719_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1719_run0 0 0 3 7 (77677080496701) false).map Grid.toRows)
private def box27686_22_gram1719_left : Option (Grid 12) := box27686_22_gram1719_leftRows.map Grid.ofRows
private theorem box27686_22_gram1719_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1719_run0 0 0 3 7 (77677080496701) false = box27686_22_gram1719_left := by decide +kernel

private def box27686_22_gram1719_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1719_run0 0 0 3 7 (77677080496701) true).map Grid.toRows)
private def box27686_22_gram1719_right : Option (Grid 12) := box27686_22_gram1719_rightRows.map Grid.ofRows
private theorem box27686_22_gram1719_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1719_run0 0 0 3 7 (77677080496701) true = box27686_22_gram1719_right := by decide +kernel

private def box27686_22_gram1720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1719_left.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
private def box27686_22_gram1720_run0 : Option (Grid 12) := box27686_22_gram1720_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1720_run0_eq : (box27686_22_gram1719_left.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_22_gram1720_run0 := by decide +kernel

private theorem box27686_22_gram1720_run : box27686_22_gram1719_left.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_22_gram1720_run0 :=
  box27686_22_gram1720_run0_eq

private def box27686_22_gram1720_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1720_run0 0 0 1 7 (-82539853424831) false).map Grid.toRows)
private def box27686_22_gram1720_left : Option (Grid 12) := box27686_22_gram1720_leftRows.map Grid.ofRows
private theorem box27686_22_gram1720_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1720_run0 0 0 1 7 (-82539853424831) false = box27686_22_gram1720_left := by decide +kernel

private def box27686_22_gram1720_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1720_run0 0 0 1 7 (-82539853424831) true).map Grid.toRows)
private def box27686_22_gram1720_right : Option (Grid 12) := box27686_22_gram1720_rightRows.map Grid.ofRows
private theorem box27686_22_gram1720_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1720_run0 0 0 1 7 (-82539853424831) true = box27686_22_gram1720_right := by decide +kernel

private def box27686_22_gram1721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1720_left.bind (run row27686Orientation.signs 18 0x84939840849380736372974084a787a350314031a471a371637153714371327175317031))).map Grid.toRows)
private def box27686_22_gram1721_run0 : Option (Grid 12) := box27686_22_gram1721_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1721_run0_eq : (box27686_22_gram1720_left.bind (run row27686Orientation.signs 18 0x84939840849380736372974084a787a350314031a471a371637153714371327175317031)) = box27686_22_gram1721_run0 := by decide +kernel

private theorem box27686_22_gram1721_run : box27686_22_gram1720_left.bind (run row27686Orientation.signs 18 0x84939840849380736372974084a787a350314031a471a371637153714371327175317031) = box27686_22_gram1721_run0 :=
  box27686_22_gram1721_run0_eq

private def box27686_22_gram1721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1721_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram1721_left : Option (Grid 12) := box27686_22_gram1721_leftRows.map Grid.ofRows
private theorem box27686_22_gram1721_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1721_run0 0 0 1 10 (128174959840615) false = box27686_22_gram1721_left := by decide +kernel

private def box27686_22_gram1721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1721_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram1721_right : Option (Grid 12) := box27686_22_gram1721_rightRows.map Grid.ofRows
private theorem box27686_22_gram1721_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1721_run0 0 0 1 10 (128174959840615) true = box27686_22_gram1721_right := by decide +kernel

private def box27686_22_gram1722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1721_left.bind (run row27686Orientation.signs 15 0x93a8a39898a3a9839873a341a940984084a787a380a3a073a471a051a341))).map Grid.toRows)
private def box27686_22_gram1722_run0 : Option (Grid 12) := box27686_22_gram1722_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1722_run0_eq : (box27686_22_gram1721_left.bind (run row27686Orientation.signs 15 0x93a8a39898a3a9839873a341a940984084a787a380a3a073a471a051a341)) = box27686_22_gram1722_run0 := by decide +kernel

private theorem box27686_22_gram1722_run : box27686_22_gram1721_left.bind (run row27686Orientation.signs 15 0x93a8a39898a3a9839873a341a940984084a787a380a3a073a471a051a341) = box27686_22_gram1722_run0 :=
  box27686_22_gram1722_run0_eq

def box27686_22_gram1722 : Tree 12 := .close 15 0x93a8a39898a3a9839873a341a940984084a787a380a3a073a471a051a341
private theorem box27686_22_gram1722_checked : box27686_22_gram1722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1721_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1722_run (by decide +kernel)

private def box27686_22_gram1723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1721_right.bind (run row27686Orientation.signs 32 0x98b696a3a6538621632186b963a996b861a581939173a621862182a0a940984086b961a596a390a38073a62187a084a0a940984061a590a3a983a2738073a653635282718741a341403187a084a021308493819352738073914363724351a051503198a03270a940984084a787a37653547153717051a341a675a07375a1a471a051a341))).map Grid.toRows)
private def box27686_22_gram1723_run0 : Option (Grid 12) := box27686_22_gram1723_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1723_run0_eq : (box27686_22_gram1721_right.bind (run row27686Orientation.signs 32 0x98b696a3a6538621632186b963a996b861a581939173a621862182a0a940984086b961a596a390a38073a62187a084a0a940984061a590a3a983a2738073a653635282718741a341403187a084a021308493819352738073914363724351a051503198a03270a940984084a787a37653547153717051a341a675a07375a1a471a051a341)) = box27686_22_gram1723_run0 := by decide +kernel

private def box27686_22_gram1723_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1723_run0.bind (run row27686Orientation.signs 32 0x98b696a3a6538621632186b963a996b861a581939173a621862182a0a940984086b961a596a390a38073a62187a084a0a940984061a590a3a983a2738073a65363528271))).map Grid.toRows)
private def box27686_22_gram1723_run32 : Option (Grid 12) := box27686_22_gram1723_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1723_run32_eq : (box27686_22_gram1723_run0.bind (run row27686Orientation.signs 32 0x98b696a3a6538621632186b963a996b861a581939173a621862182a0a940984086b961a596a390a38073a62187a084a0a940984061a590a3a983a2738073a65363528271)) = box27686_22_gram1723_run32 := by decide +kernel

private def box27686_22_gram1723_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1723_run32.bind (run row27686Orientation.signs 2 0x98b696a3))).map Grid.toRows)
private def box27686_22_gram1723_run64 : Option (Grid 12) := box27686_22_gram1723_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1723_run64_eq : (box27686_22_gram1723_run32.bind (run row27686Orientation.signs 2 0x98b696a3)) = box27686_22_gram1723_run64 := by decide +kernel

private theorem box27686_22_gram1723_run : box27686_22_gram1721_right.bind (run row27686Orientation.signs 66 0x98b696a3a6538621632186b963a996b861a581939173a621862182a0a940984086b961a596a390a38073a62187a084a0a940984061a590a3a983a2738073a653635282718741a341403187a084a021308493819352738073914363724351a051503198a03270a940984084a787a37653547153717051a341a675a07375a1a471a051a341) = box27686_22_gram1723_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x98b696a3a6538621632186b963a996b861a581939173a621862182a0a940984086b961a596a390a38073a62187a084a0a940984061a590a3a983a2738073a653635282718741a341403187a084a021308493819352738073914363724351a051503198a03270a940984084a787a37653547153717051a341a675a07375a1a471a051a341 box27686_22_gram1723_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x98b696a3a6538621632186b963a996b861a581939173a621862182a0a940984086b961a596a390a38073a62187a084a0a940984061a590a3a983a2738073a65363528271 box27686_22_gram1723_run32_eq (box27686_22_gram1723_run64_eq))

def box27686_22_gram1723 : Tree 12 := .close 66 0x98b696a3a6538621632186b963a996b861a581939173a621862182a0a940984086b961a596a390a38073a62187a084a0a940984061a590a3a983a2738073a653635282718741a341403187a084a021308493819352738073914363724351a051503198a03270a940984084a787a37653547153717051a341a675a07375a1a471a051a341
private theorem box27686_22_gram1723_checked : box27686_22_gram1723.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1721_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1723_run (by decide +kernel)

def box27686_22_gram1721 : Tree 12 := .split 18 0x84939840849380736372974084a787a350314031a471a371637153714371327175317031 1 10 (128174959840615) box27686_22_gram1722 box27686_22_gram1723
private theorem box27686_22_gram1721_checked : box27686_22_gram1721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1720_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1721_run box27686_22_gram1721_left_eq box27686_22_gram1721_right_eq box27686_22_gram1722_checked box27686_22_gram1723_checked

private def box27686_22_gram1724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1720_right.bind (run row27686Orientation.signs 6 0x403184939143637143717031))).map Grid.toRows)
private def box27686_22_gram1724_run0 : Option (Grid 12) := box27686_22_gram1724_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1724_run0_eq : (box27686_22_gram1720_right.bind (run row27686Orientation.signs 6 0x403184939143637143717031)) = box27686_22_gram1724_run0 := by decide +kernel

private theorem box27686_22_gram1724_run : box27686_22_gram1720_right.bind (run row27686Orientation.signs 6 0x403184939143637143717031) = box27686_22_gram1724_run0 :=
  box27686_22_gram1724_run0_eq

private def box27686_22_gram1724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1724_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram1724_left : Option (Grid 12) := box27686_22_gram1724_leftRows.map Grid.ofRows
private theorem box27686_22_gram1724_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1724_run0 0 0 1 10 (128174959840615) false = box27686_22_gram1724_left := by decide +kernel

private def box27686_22_gram1724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1724_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram1724_right : Option (Grid 12) := box27686_22_gram1724_rightRows.map Grid.ofRows
private theorem box27686_22_gram1724_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1724_run0 0 0 1 10 (128174959840615) true = box27686_22_gram1724_right := by decide +kernel

private def box27686_22_gram1725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1724_left.bind (run row27686Orientation.signs 32 0x409884a7a4879873807387a19741874181939173984084a79174978387a18741849381939843847198a084a08490a940984084a787a380a3a073a471a371a051))).map Grid.toRows)
private def box27686_22_gram1725_run0 : Option (Grid 12) := box27686_22_gram1725_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1725_run0_eq : (box27686_22_gram1724_left.bind (run row27686Orientation.signs 32 0x409884a7a4879873807387a19741874181939173984084a79174978387a18741849381939843847198a084a08490a940984084a787a380a3a073a471a371a051)) = box27686_22_gram1725_run0 := by decide +kernel

private theorem box27686_22_gram1725_run : box27686_22_gram1724_left.bind (run row27686Orientation.signs 32 0x409884a7a4879873807387a19741874181939173984084a79174978387a18741849381939843847198a084a08490a940984084a787a380a3a073a471a371a051) = box27686_22_gram1725_run0 :=
  box27686_22_gram1725_run0_eq

def box27686_22_gram1725 : Tree 12 := .close 32 0x409884a7a4879873807387a19741874181939173984084a79174978387a18741849381939843847198a084a08490a940984084a787a380a3a073a471a371a051
private theorem box27686_22_gram1725_checked : box27686_22_gram1725.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1724_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1725_run (by decide +kernel)

private def box27686_22_gram1726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1724_right.bind (run row27686Orientation.signs 16 0x984084a084938073984084a787a3a0738073a341a67587a375a1a471a371a051))).map Grid.toRows)
private def box27686_22_gram1726_run0 : Option (Grid 12) := box27686_22_gram1726_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1726_run0_eq : (box27686_22_gram1724_right.bind (run row27686Orientation.signs 16 0x984084a084938073984084a787a3a0738073a341a67587a375a1a471a371a051)) = box27686_22_gram1726_run0 := by decide +kernel

private theorem box27686_22_gram1726_run : box27686_22_gram1724_right.bind (run row27686Orientation.signs 16 0x984084a084938073984084a787a3a0738073a341a67587a375a1a471a371a051) = box27686_22_gram1726_run0 :=
  box27686_22_gram1726_run0_eq

private def box27686_22_gram1726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1726_run0 0 0 3 7 (71751657061631) false).map Grid.toRows)
private def box27686_22_gram1726_left : Option (Grid 12) := box27686_22_gram1726_leftRows.map Grid.ofRows
private theorem box27686_22_gram1726_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1726_run0 0 0 3 7 (71751657061631) false = box27686_22_gram1726_left := by decide +kernel

private def box27686_22_gram1726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1726_run0 0 0 3 7 (71751657061631) true).map Grid.toRows)
private def box27686_22_gram1726_right : Option (Grid 12) := box27686_22_gram1726_rightRows.map Grid.ofRows
private theorem box27686_22_gram1726_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1726_run0 0 0 3 7 (71751657061631) true = box27686_22_gram1726_right := by decide +kernel

private def box27686_22_gram1727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1726_left.bind (run row27686Orientation.signs 32 0x409898b696759783807387a1967195718621762184a086b996b882a761a596a38193827391738073769287a18741a6218621984082a761a596a392a381939783a273827391738073a653635287a1874184a092a032a0a94097408193978398735273217380739043637287a1a051503140313270974084938193a983765391436372a3715371437170313270))).map Grid.toRows)
private def box27686_22_gram1727_run0 : Option (Grid 12) := box27686_22_gram1727_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1727_run0_eq : (box27686_22_gram1726_left.bind (run row27686Orientation.signs 32 0x409898b696759783807387a1967195718621762184a086b996b882a761a596a38193827391738073769287a18741a6218621984082a761a596a392a381939783a273827391738073a653635287a1874184a092a032a0a94097408193978398735273217380739043637287a1a051503140313270974084938193a983765391436372a3715371437170313270)) = box27686_22_gram1727_run0 := by decide +kernel

private def box27686_22_gram1727_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1727_run0.bind (run row27686Orientation.signs 32 0x409898b696759783807387a1967195718621762184a086b996b882a761a596a38193827391738073769287a18741a6218621984082a761a596a392a381939783a273827391738073a6536352))).map Grid.toRows)
private def box27686_22_gram1727_run32 : Option (Grid 12) := box27686_22_gram1727_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1727_run32_eq : (box27686_22_gram1727_run0.bind (run row27686Orientation.signs 32 0x409898b696759783807387a1967195718621762184a086b996b882a761a596a38193827391738073769287a18741a6218621984082a761a596a392a381939783a273827391738073a6536352)) = box27686_22_gram1727_run32 := by decide +kernel

private def box27686_22_gram1727_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1727_run32.bind (run row27686Orientation.signs 6 0x409898b696759783807387a1))).map Grid.toRows)
private def box27686_22_gram1727_run64 : Option (Grid 12) := box27686_22_gram1727_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1727_run64_eq : (box27686_22_gram1727_run32.bind (run row27686Orientation.signs 6 0x409898b696759783807387a1)) = box27686_22_gram1727_run64 := by decide +kernel

private theorem box27686_22_gram1727_run : box27686_22_gram1726_left.bind (run row27686Orientation.signs 70 0x409898b696759783807387a1967195718621762184a086b996b882a761a596a38193827391738073769287a18741a6218621984082a761a596a392a381939783a273827391738073a653635287a1874184a092a032a0a94097408193978398735273217380739043637287a1a051503140313270974084938193a983765391436372a3715371437170313270) = box27686_22_gram1727_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x409898b696759783807387a1967195718621762184a086b996b882a761a596a38193827391738073769287a18741a6218621984082a761a596a392a381939783a273827391738073a653635287a1874184a092a032a0a94097408193978398735273217380739043637287a1a051503140313270974084938193a983765391436372a3715371437170313270 box27686_22_gram1727_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x409898b696759783807387a1967195718621762184a086b996b882a761a596a38193827391738073769287a18741a6218621984082a761a596a392a381939783a273827391738073a6536352 box27686_22_gram1727_run32_eq (box27686_22_gram1727_run64_eq))

def box27686_22_gram1727 : Tree 12 := .close 70 0x409898b696759783807387a1967195718621762184a086b996b882a761a596a38193827391738073769287a18741a6218621984082a761a596a392a381939783a273827391738073a653635287a1874184a092a032a0a94097408193978398735273217380739043637287a1a051503140313270974084938193a983765391436372a3715371437170313270
private theorem box27686_22_gram1727_checked : box27686_22_gram1727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1726_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1727_run (by decide +kernel)

private def box27686_22_gram1728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1726_right.bind (run row27686Orientation.signs 32 0x98b69675967186217621984086b996b882a761a596a397838273807387a195718741a6218621984082a761a5819382739173a65376536352874184a0a980a94097409783a273527321738073637287a1a05150314031327084938193765391436372a371637153714371327170313270))).map Grid.toRows)
private def box27686_22_gram1728_run0 : Option (Grid 12) := box27686_22_gram1728_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1728_run0_eq : (box27686_22_gram1726_right.bind (run row27686Orientation.signs 32 0x98b69675967186217621984086b996b882a761a596a397838273807387a195718741a6218621984082a761a5819382739173a65376536352874184a0a980a94097409783a273527321738073637287a1a05150314031327084938193765391436372a371637153714371327170313270)) = box27686_22_gram1728_run0 := by decide +kernel

private def box27686_22_gram1728_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1728_run0.bind (run row27686Orientation.signs 24 0x98b69675967186217621984086b996b882a761a596a397838273807387a195718741a6218621984082a761a581938273))).map Grid.toRows)
private def box27686_22_gram1728_run32 : Option (Grid 12) := box27686_22_gram1728_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1728_run32_eq : (box27686_22_gram1728_run0.bind (run row27686Orientation.signs 24 0x98b69675967186217621984086b996b882a761a596a397838273807387a195718741a6218621984082a761a581938273)) = box27686_22_gram1728_run32 := by decide +kernel

private theorem box27686_22_gram1728_run : box27686_22_gram1726_right.bind (run row27686Orientation.signs 56 0x98b69675967186217621984086b996b882a761a596a397838273807387a195718741a6218621984082a761a5819382739173a65376536352874184a0a980a94097409783a273527321738073637287a1a05150314031327084938193765391436372a371637153714371327170313270) = box27686_22_gram1728_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x98b69675967186217621984086b996b882a761a596a397838273807387a195718741a6218621984082a761a5819382739173a65376536352874184a0a980a94097409783a273527321738073637287a1a05150314031327084938193765391436372a371637153714371327170313270 box27686_22_gram1728_run0_eq (box27686_22_gram1728_run32_eq)

def box27686_22_gram1728 : Tree 12 := .close 56 0x98b69675967186217621984086b996b882a761a596a397838273807387a195718741a6218621984082a761a5819382739173a65376536352874184a0a980a94097409783a273527321738073637287a1a05150314031327084938193765391436372a371637153714371327170313270
private theorem box27686_22_gram1728_checked : box27686_22_gram1728.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1726_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1728_run (by decide +kernel)

def box27686_22_gram1726 : Tree 12 := .split 16 0x984084a084938073984084a787a3a0738073a341a67587a375a1a471a371a051 3 7 (71751657061631) box27686_22_gram1727 box27686_22_gram1728
private theorem box27686_22_gram1726_checked : box27686_22_gram1726.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1724_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1726_run box27686_22_gram1726_left_eq box27686_22_gram1726_right_eq box27686_22_gram1727_checked box27686_22_gram1728_checked

def box27686_22_gram1724 : Tree 12 := .split 6 0x403184939143637143717031 1 10 (128174959840615) box27686_22_gram1725 box27686_22_gram1726
private theorem box27686_22_gram1724_checked : box27686_22_gram1724.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1720_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1724_run box27686_22_gram1724_left_eq box27686_22_gram1724_right_eq box27686_22_gram1725_checked box27686_22_gram1726_checked

def box27686_22_gram1720 : Tree 12 := .split 3 0x923032707031 1 7 (-82539853424831) box27686_22_gram1721 box27686_22_gram1724
private theorem box27686_22_gram1720_checked : box27686_22_gram1720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1719_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1720_run box27686_22_gram1720_left_eq box27686_22_gram1720_right_eq box27686_22_gram1721_checked box27686_22_gram1724_checked

private def box27686_22_gram1729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1719_right.bind (run row27686Orientation.signs 2 0x32717531))).map Grid.toRows)
private def box27686_22_gram1729_run0 : Option (Grid 12) := box27686_22_gram1729_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1729_run0_eq : (box27686_22_gram1719_right.bind (run row27686Orientation.signs 2 0x32717531)) = box27686_22_gram1729_run0 := by decide +kernel

private theorem box27686_22_gram1729_run : box27686_22_gram1719_right.bind (run row27686Orientation.signs 2 0x32717531) = box27686_22_gram1729_run0 :=
  box27686_22_gram1729_run0_eq

private def box27686_22_gram1729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1729_run0 0 0 1 7 (-82539853424831) false).map Grid.toRows)
private def box27686_22_gram1729_left : Option (Grid 12) := box27686_22_gram1729_leftRows.map Grid.ofRows
private theorem box27686_22_gram1729_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1729_run0 0 0 1 7 (-82539853424831) false = box27686_22_gram1729_left := by decide +kernel

private def box27686_22_gram1729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1729_run0 0 0 1 7 (-82539853424831) true).map Grid.toRows)
private def box27686_22_gram1729_right : Option (Grid 12) := box27686_22_gram1729_rightRows.map Grid.ofRows
private theorem box27686_22_gram1729_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1729_run0 0 0 1 7 (-82539853424831) true = box27686_22_gram1729_right := by decide +kernel

private def box27686_22_gram1730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1729_left.bind (run row27686Orientation.signs 32 0x43a843a773a5a375a38475a1a4715371435184a0a4908490a98090a8a17580a4a08498a38493a9838073984375a1a47154714351a051403198a084a0a940a375a17587a38493a07375a1a4715471a4514351a05154314031983084a7a375a175807375a1a4715471a37153714371873175317031))).map Grid.toRows)
private def box27686_22_gram1730_run0 : Option (Grid 12) := box27686_22_gram1730_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1730_run0_eq : (box27686_22_gram1729_left.bind (run row27686Orientation.signs 32 0x43a843a773a5a375a38475a1a4715371435184a0a4908490a98090a8a17580a4a08498a38493a9838073984375a1a47154714351a051403198a084a0a940a375a17587a38493a07375a1a4715471a4514351a05154314031983084a7a375a175807375a1a4715471a37153714371873175317031)) = box27686_22_gram1730_run0 := by decide +kernel

private def box27686_22_gram1730_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1730_run0.bind (run row27686Orientation.signs 26 0x43a843a773a5a375a38475a1a4715371435184a0a4908490a98090a8a17580a4a08498a38493a9838073984375a1a47154714351))).map Grid.toRows)
private def box27686_22_gram1730_run32 : Option (Grid 12) := box27686_22_gram1730_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1730_run32_eq : (box27686_22_gram1730_run0.bind (run row27686Orientation.signs 26 0x43a843a773a5a375a38475a1a4715371435184a0a4908490a98090a8a17580a4a08498a38493a9838073984375a1a47154714351)) = box27686_22_gram1730_run32 := by decide +kernel

private theorem box27686_22_gram1730_run : box27686_22_gram1729_left.bind (run row27686Orientation.signs 58 0x43a843a773a5a375a38475a1a4715371435184a0a4908490a98090a8a17580a4a08498a38493a9838073984375a1a47154714351a051403198a084a0a940a375a17587a38493a07375a1a4715471a4514351a05154314031983084a7a375a175807375a1a4715471a37153714371873175317031) = box27686_22_gram1730_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x43a843a773a5a375a38475a1a4715371435184a0a4908490a98090a8a17580a4a08498a38493a9838073984375a1a47154714351a051403198a084a0a940a375a17587a38493a07375a1a4715471a4514351a05154314031983084a7a375a175807375a1a4715471a37153714371873175317031 box27686_22_gram1730_run0_eq (box27686_22_gram1730_run32_eq)

def box27686_22_gram1730 : Tree 12 := .close 58 0x43a843a773a5a375a38475a1a4715371435184a0a4908490a98090a8a17580a4a08498a38493a9838073984375a1a47154714351a051403198a084a0a940a375a17587a38493a07375a1a4715471a4514351a05154314031983084a7a375a175807375a1a4715471a37153714371873175317031
private theorem box27686_22_gram1730_checked : box27686_22_gram1730.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1729_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1730_run (by decide +kernel)

private def box27686_22_gram1731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1729_right.bind (run row27686Orientation.signs 17 0x81939840849384a09840403184a084a787a3a073807350739143a471a37143717031))).map Grid.toRows)
private def box27686_22_gram1731_run0 : Option (Grid 12) := box27686_22_gram1731_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1731_run0_eq : (box27686_22_gram1729_right.bind (run row27686Orientation.signs 17 0x81939840849384a09840403184a084a787a3a073807350739143a471a37143717031)) = box27686_22_gram1731_run0 := by decide +kernel

private theorem box27686_22_gram1731_run : box27686_22_gram1729_right.bind (run row27686Orientation.signs 17 0x81939840849384a09840403184a084a787a3a073807350739143a471a37143717031) = box27686_22_gram1731_run0 :=
  box27686_22_gram1731_run0_eq

private def box27686_22_gram1731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1731_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram1731_left : Option (Grid 12) := box27686_22_gram1731_leftRows.map Grid.ofRows
private theorem box27686_22_gram1731_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1731_run0 0 0 1 10 (128174959840615) false = box27686_22_gram1731_left := by decide +kernel

private def box27686_22_gram1731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1731_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram1731_right : Option (Grid 12) := box27686_22_gram1731_rightRows.map Grid.ofRows
private theorem box27686_22_gram1731_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1731_run0 0 0 1 10 (128174959840615) true = box27686_22_gram1731_right := by decide +kernel

private def box27686_22_gram1732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1731_left.bind (run row27686Orientation.signs 32 0x917397a1a980984090a8a084917497839173807387a1a481874184a08490a9409840a084819397839173807387a1917484938193978387a198a084a0a94087a380a3a471a371a051))).map Grid.toRows)
private def box27686_22_gram1732_run0 : Option (Grid 12) := box27686_22_gram1732_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1732_run0_eq : (box27686_22_gram1731_left.bind (run row27686Orientation.signs 32 0x917397a1a980984090a8a084917497839173807387a1a481874184a08490a9409840a084819397839173807387a1917484938193978387a198a084a0a94087a380a3a471a371a051)) = box27686_22_gram1732_run0 := by decide +kernel

private def box27686_22_gram1732_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1732_run0.bind (run row27686Orientation.signs 4 0x917397a1a9809840))).map Grid.toRows)
private def box27686_22_gram1732_run32 : Option (Grid 12) := box27686_22_gram1732_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1732_run32_eq : (box27686_22_gram1732_run0.bind (run row27686Orientation.signs 4 0x917397a1a9809840)) = box27686_22_gram1732_run32 := by decide +kernel

private theorem box27686_22_gram1732_run : box27686_22_gram1731_left.bind (run row27686Orientation.signs 36 0x917397a1a980984090a8a084917497839173807387a1a481874184a08490a9409840a084819397839173807387a1917484938193978387a198a084a0a94087a380a3a471a371a051) = box27686_22_gram1732_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x917397a1a980984090a8a084917497839173807387a1a481874184a08490a9409840a084819397839173807387a1917484938193978387a198a084a0a94087a380a3a471a371a051 box27686_22_gram1732_run0_eq (box27686_22_gram1732_run32_eq)

def box27686_22_gram1732 : Tree 12 := .close 36 0x917397a1a980984090a8a084917497839173807387a1a481874184a08490a9409840a084819397839173807387a1917484938193978387a198a084a0a94087a380a3a471a371a051
private theorem box27686_22_gram1732_checked : box27686_22_gram1732.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1731_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1732_run (by decide +kernel)

private def box27686_22_gram1733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1731_right.bind (run row27686Orientation.signs 15 0x98408073637287a3527376536372a3514351a051327054715371705175a1))).map Grid.toRows)
private def box27686_22_gram1733_run0 : Option (Grid 12) := box27686_22_gram1733_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1733_run0_eq : (box27686_22_gram1731_right.bind (run row27686Orientation.signs 15 0x98408073637287a3527376536372a3514351a051327054715371705175a1)) = box27686_22_gram1733_run0 := by decide +kernel

private theorem box27686_22_gram1733_run : box27686_22_gram1731_right.bind (run row27686Orientation.signs 15 0x98408073637287a3527376536372a3514351a051327054715371705175a1) = box27686_22_gram1733_run0 :=
  box27686_22_gram1733_run0_eq

private def box27686_22_gram1733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1733_run0 0 0 3 7 (83602503931771) false).map Grid.toRows)
private def box27686_22_gram1733_left : Option (Grid 12) := box27686_22_gram1733_leftRows.map Grid.ofRows
private theorem box27686_22_gram1733_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1733_run0 0 0 3 7 (83602503931771) false = box27686_22_gram1733_left := by decide +kernel

private def box27686_22_gram1733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1733_run0 0 0 3 7 (83602503931771) true).map Grid.toRows)
private def box27686_22_gram1733_right : Option (Grid 12) := box27686_22_gram1733_rightRows.map Grid.ofRows
private theorem box27686_22_gram1733_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1733_run0 0 0 3 7 (83602503931771) true = box27686_22_gram1733_right := by decide +kernel

private def box27686_22_gram1734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1733_left.bind (run row27686Orientation.signs 32 0x86b996b898b696759783984387a196718621762184a082a09740213061a581939873a273827380737653954387a1957187414031a62184a032709740213061a587a384938193a273a65391436352a3715371437170313270))).map Grid.toRows)
private def box27686_22_gram1734_run0 : Option (Grid 12) := box27686_22_gram1734_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1734_run0_eq : (box27686_22_gram1733_left.bind (run row27686Orientation.signs 32 0x86b996b898b696759783984387a196718621762184a082a09740213061a581939873a273827380737653954387a1957187414031a62184a032709740213061a587a384938193a273a65391436352a3715371437170313270)) = box27686_22_gram1734_run0 := by decide +kernel

private def box27686_22_gram1734_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1734_run0.bind (run row27686Orientation.signs 12 0x86b996b898b696759783984387a196718621762184a082a0))).map Grid.toRows)
private def box27686_22_gram1734_run32 : Option (Grid 12) := box27686_22_gram1734_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1734_run32_eq : (box27686_22_gram1734_run0.bind (run row27686Orientation.signs 12 0x86b996b898b696759783984387a196718621762184a082a0)) = box27686_22_gram1734_run32 := by decide +kernel

private theorem box27686_22_gram1734_run : box27686_22_gram1733_left.bind (run row27686Orientation.signs 44 0x86b996b898b696759783984387a196718621762184a082a09740213061a581939873a273827380737653954387a1957187414031a62184a032709740213061a587a384938193a273a65391436352a3715371437170313270) = box27686_22_gram1734_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x86b996b898b696759783984387a196718621762184a082a09740213061a581939873a273827380737653954387a1957187414031a62184a032709740213061a587a384938193a273a65391436352a3715371437170313270 box27686_22_gram1734_run0_eq (box27686_22_gram1734_run32_eq)

def box27686_22_gram1734 : Tree 12 := .close 44 0x86b996b898b696759783984387a196718621762184a082a09740213061a581939873a273827380737653954387a1957187414031a62184a032709740213061a587a384938193a273a65391436352a3715371437170313270
private theorem box27686_22_gram1734_checked : box27686_22_gram1734.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1733_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1734_run (by decide +kernel)

private def box27686_22_gram1735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1733_right.bind (run row27686Orientation.signs 32 0x862182a0213086b996b89675617598a3a9838673a2738273807398439543635287a19571a3518741762187a084a03270a9409740213061a5849381935273a0738073a653765391436352a3716371537143713271705175317031))).map Grid.toRows)
private def box27686_22_gram1735_run0 : Option (Grid 12) := box27686_22_gram1735_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1735_run0_eq : (box27686_22_gram1733_right.bind (run row27686Orientation.signs 32 0x862182a0213086b996b89675617598a3a9838673a2738273807398439543635287a19571a3518741762187a084a03270a9409740213061a5849381935273a0738073a653765391436352a3716371537143713271705175317031)) = box27686_22_gram1735_run0 := by decide +kernel

private def box27686_22_gram1735_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1735_run0.bind (run row27686Orientation.signs 13 0x862182a0213086b996b89675617598a3a9838673a27382738073))).map Grid.toRows)
private def box27686_22_gram1735_run32 : Option (Grid 12) := box27686_22_gram1735_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1735_run32_eq : (box27686_22_gram1735_run0.bind (run row27686Orientation.signs 13 0x862182a0213086b996b89675617598a3a9838673a27382738073)) = box27686_22_gram1735_run32 := by decide +kernel

private theorem box27686_22_gram1735_run : box27686_22_gram1733_right.bind (run row27686Orientation.signs 45 0x862182a0213086b996b89675617598a3a9838673a2738273807398439543635287a19571a3518741762187a084a03270a9409740213061a5849381935273a0738073a653765391436352a3716371537143713271705175317031) = box27686_22_gram1735_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x862182a0213086b996b89675617598a3a9838673a2738273807398439543635287a19571a3518741762187a084a03270a9409740213061a5849381935273a0738073a653765391436352a3716371537143713271705175317031 box27686_22_gram1735_run0_eq (box27686_22_gram1735_run32_eq)

def box27686_22_gram1735 : Tree 12 := .close 45 0x862182a0213086b996b89675617598a3a9838673a2738273807398439543635287a19571a3518741762187a084a03270a9409740213061a5849381935273a0738073a653765391436352a3716371537143713271705175317031
private theorem box27686_22_gram1735_checked : box27686_22_gram1735.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1733_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1735_run (by decide +kernel)

def box27686_22_gram1733 : Tree 12 := .split 15 0x98408073637287a3527376536372a3514351a051327054715371705175a1 3 7 (83602503931771) box27686_22_gram1734 box27686_22_gram1735
private theorem box27686_22_gram1733_checked : box27686_22_gram1733.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1731_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1733_run box27686_22_gram1733_left_eq box27686_22_gram1733_right_eq box27686_22_gram1734_checked box27686_22_gram1735_checked

def box27686_22_gram1731 : Tree 12 := .split 17 0x81939840849384a09840403184a084a787a3a073807350739143a471a37143717031 1 10 (128174959840615) box27686_22_gram1732 box27686_22_gram1733
private theorem box27686_22_gram1731_checked : box27686_22_gram1731.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1729_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1731_run box27686_22_gram1731_left_eq box27686_22_gram1731_right_eq box27686_22_gram1732_checked box27686_22_gram1733_checked

def box27686_22_gram1729 : Tree 12 := .split 2 0x32717531 1 7 (-82539853424831) box27686_22_gram1730 box27686_22_gram1731
private theorem box27686_22_gram1729_checked : box27686_22_gram1729.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1719_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1729_run box27686_22_gram1729_left_eq box27686_22_gram1729_right_eq box27686_22_gram1730_checked box27686_22_gram1731_checked

def box27686_22_gram1719 : Tree 12 := .split 3 0xa051507375a1 3 7 (77677080496701) box27686_22_gram1720 box27686_22_gram1729
theorem box27686_22_gram1719_checked : box27686_22_gram1719.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1718_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1719_run box27686_22_gram1719_left_eq box27686_22_gram1719_right_eq box27686_22_gram1720_checked box27686_22_gram1729_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
