module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram692_left.bind (run row27686Orientation.signs 5 0x87a3a341403191434371))).map Grid.toRows)
private def box27686_25_gram693_run0 : Option (Grid 12) := box27686_25_gram693_run0Rows.map Grid.ofRows
private theorem box27686_25_gram693_run0_eq : (box27686_25_gram692_left.bind (run row27686Orientation.signs 5 0x87a3a341403191434371)) = box27686_25_gram693_run0 := by decide +kernel

private theorem box27686_25_gram693_run : box27686_25_gram692_left.bind (run row27686Orientation.signs 5 0x87a3a341403191434371) = box27686_25_gram693_run0 :=
  box27686_25_gram693_run0_eq

private def box27686_25_gram693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram693_run0 0 0 1 7 (-106521794291262) false).map Grid.toRows)
private def box27686_25_gram693_left : Option (Grid 12) := box27686_25_gram693_leftRows.map Grid.ofRows
private theorem box27686_25_gram693_left_eq : splitChild? row27686Orientation.signs box27686_25_gram693_run0 0 0 1 7 (-106521794291262) false = box27686_25_gram693_left := by decide +kernel

private def box27686_25_gram693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram693_run0 0 0 1 7 (-106521794291262) true).map Grid.toRows)
private def box27686_25_gram693_right : Option (Grid 12) := box27686_25_gram693_rightRows.map Grid.ofRows
private theorem box27686_25_gram693_right_eq : splitChild? row27686Orientation.signs box27686_25_gram693_run0 0 0 1 7 (-106521794291262) true = box27686_25_gram693_right := by decide +kernel

private def box27686_25_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram693_left.bind (run row27686Orientation.signs 16 0x9840847184a787a387938493a34140319740981080739143a471437197417031))).map Grid.toRows)
private def box27686_25_gram694_run0 : Option (Grid 12) := box27686_25_gram694_run0Rows.map Grid.ofRows
private theorem box27686_25_gram694_run0_eq : (box27686_25_gram693_left.bind (run row27686Orientation.signs 16 0x9840847184a787a387938493a34140319740981080739143a471437197417031)) = box27686_25_gram694_run0 := by decide +kernel

private theorem box27686_25_gram694_run : box27686_25_gram693_left.bind (run row27686Orientation.signs 16 0x9840847184a787a387938493a34140319740981080739143a471437197417031) = box27686_25_gram694_run0 :=
  box27686_25_gram694_run0_eq

private def box27686_25_gram694_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram694_run0 0 0 1 10 (151801487603032) false).map Grid.toRows)
private def box27686_25_gram694_left : Option (Grid 12) := box27686_25_gram694_leftRows.map Grid.ofRows
private theorem box27686_25_gram694_left_eq : splitChild? row27686Orientation.signs box27686_25_gram694_run0 0 0 1 10 (151801487603032) false = box27686_25_gram694_left := by decide +kernel

private def box27686_25_gram694_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram694_run0 0 0 1 10 (151801487603032) true).map Grid.toRows)
private def box27686_25_gram694_right : Option (Grid 12) := box27686_25_gram694_rightRows.map Grid.ofRows
private theorem box27686_25_gram694_right_eq : splitChild? row27686Orientation.signs box27686_25_gram694_run0 0 0 1 10 (151801487603032) true = box27686_25_gram694_right := by decide +kernel

private def box27686_25_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram694_left.bind (run row27686Orientation.signs 4 0xa34175a154a1a471))).map Grid.toRows)
private def box27686_25_gram695_run0 : Option (Grid 12) := box27686_25_gram695_run0Rows.map Grid.ofRows
private theorem box27686_25_gram695_run0_eq : (box27686_25_gram694_left.bind (run row27686Orientation.signs 4 0xa34175a154a1a471)) = box27686_25_gram695_run0 := by decide +kernel

private theorem box27686_25_gram695_run : box27686_25_gram694_left.bind (run row27686Orientation.signs 4 0xa34175a154a1a471) = box27686_25_gram695_run0 :=
  box27686_25_gram695_run0_eq

private def box27686_25_gram695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram695_run0 0 0 3 7 (1974459048816) false).map Grid.toRows)
private def box27686_25_gram695_left : Option (Grid 12) := box27686_25_gram695_leftRows.map Grid.ofRows
private theorem box27686_25_gram695_left_eq : splitChild? row27686Orientation.signs box27686_25_gram695_run0 0 0 3 7 (1974459048816) false = box27686_25_gram695_left := by decide +kernel

private def box27686_25_gram695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram695_run0 0 0 3 7 (1974459048816) true).map Grid.toRows)
private def box27686_25_gram695_right : Option (Grid 12) := box27686_25_gram695_rightRows.map Grid.ofRows
private theorem box27686_25_gram695_right_eq : splitChild? row27686Orientation.signs box27686_25_gram695_run0 0 0 3 7 (1974459048816) true = box27686_25_gram695_right := by decide +kernel

private def box27686_25_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram695_left.bind (run row27686Orientation.signs 32 0xb75475b3b793b493b753b562b3a9a9b8b2a852b6b375b265ba73b573b273b732b397b375b265b5738273b781b7a8b398b198879398738173ba81a9409740b1988793b19398739173817390739740b39887a38793a9839873a2735273a0739073a34140313270974087a39073537143717031))).map Grid.toRows)
private def box27686_25_gram696_run0 : Option (Grid 12) := box27686_25_gram696_run0Rows.map Grid.ofRows
private theorem box27686_25_gram696_run0_eq : (box27686_25_gram695_left.bind (run row27686Orientation.signs 32 0xb75475b3b793b493b753b562b3a9a9b8b2a852b6b375b265ba73b573b273b732b397b375b265b5738273b781b7a8b398b198879398738173ba81a9409740b1988793b19398739173817390739740b39887a38793a9839873a2735273a0739073a34140313270974087a39073537143717031)) = box27686_25_gram696_run0 := by decide +kernel

private def box27686_25_gram696_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram696_run0.bind (run row27686Orientation.signs 25 0xb75475b3b793b493b753b562b3a9a9b8b2a852b6b375b265ba73b573b273b732b397b375b265b5738273b781b7a8b398b198))).map Grid.toRows)
private def box27686_25_gram696_run32 : Option (Grid 12) := box27686_25_gram696_run32Rows.map Grid.ofRows
private theorem box27686_25_gram696_run32_eq : (box27686_25_gram696_run0.bind (run row27686Orientation.signs 25 0xb75475b3b793b493b753b562b3a9a9b8b2a852b6b375b265ba73b573b273b732b397b375b265b5738273b781b7a8b398b198)) = box27686_25_gram696_run32 := by decide +kernel

private theorem box27686_25_gram696_run : box27686_25_gram695_left.bind (run row27686Orientation.signs 57 0xb75475b3b793b493b753b562b3a9a9b8b2a852b6b375b265ba73b573b273b732b397b375b265b5738273b781b7a8b398b198879398738173ba81a9409740b1988793b19398739173817390739740b39887a38793a9839873a2735273a0739073a34140313270974087a39073537143717031) = box27686_25_gram696_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0xb75475b3b793b493b753b562b3a9a9b8b2a852b6b375b265ba73b573b273b732b397b375b265b5738273b781b7a8b398b198879398738173ba81a9409740b1988793b19398739173817390739740b39887a38793a9839873a2735273a0739073a34140313270974087a39073537143717031 box27686_25_gram696_run0_eq (box27686_25_gram696_run32_eq)

def box27686_25_gram696 : Tree 12 := .close 57 0xb75475b3b793b493b753b562b3a9a9b8b2a852b6b375b265ba73b573b273b732b397b375b265b5738273b781b7a8b398b198879398738173ba81a9409740b1988793b19398739173817390739740b39887a38793a9839873a2735273a0739073a34140313270974087a39073537143717031
private theorem box27686_25_gram696_checked : box27686_25_gram696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram695_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram696_run (by decide +kernel)

private def box27686_25_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram695_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b398b1988793b193987391738173907397409140b39887a3879398735273a0739073a34140313270974087a39073a37143717031))).map Grid.toRows)
private def box27686_25_gram697_run0 : Option (Grid 12) := box27686_25_gram697_run0Rows.map Grid.ofRows
private theorem box27686_25_gram697_run0_eq : (box27686_25_gram695_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b398b1988793b193987391738173907397409140b39887a3879398735273a0739073a34140313270974087a39073a37143717031)) = box27686_25_gram697_run0 := by decide +kernel

private def box27686_25_gram697_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram697_run0.bind (run row27686Orientation.signs 4 0x52b6b265b573b273))).map Grid.toRows)
private def box27686_25_gram697_run32 : Option (Grid 12) := box27686_25_gram697_run32Rows.map Grid.ofRows
private theorem box27686_25_gram697_run32_eq : (box27686_25_gram697_run0.bind (run row27686Orientation.signs 4 0x52b6b265b573b273)) = box27686_25_gram697_run32 := by decide +kernel

private theorem box27686_25_gram697_run : box27686_25_gram695_right.bind (run row27686Orientation.signs 36 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b398b1988793b193987391738173907397409140b39887a3879398735273a0739073a34140313270974087a39073a37143717031) = box27686_25_gram697_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b398b1988793b193987391738173907397409140b39887a3879398735273a0739073a34140313270974087a39073a37143717031 box27686_25_gram697_run0_eq (box27686_25_gram697_run32_eq)

def box27686_25_gram697 : Tree 12 := .close 36 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b398b1988793b193987391738173907397409140b39887a3879398735273a0739073a34140313270974087a39073a37143717031
private theorem box27686_25_gram697_checked : box27686_25_gram697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram695_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram697_run (by decide +kernel)

def box27686_25_gram695 : Tree 12 := .split 4 0xa34175a154a1a471 3 7 (1974459048816) box27686_25_gram696 box27686_25_gram697
private theorem box27686_25_gram695_checked : box27686_25_gram695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram694_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram695_run box27686_25_gram695_left_eq box27686_25_gram695_right_eq box27686_25_gram696_checked box27686_25_gram697_checked

private def box27686_25_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram694_right.bind (run row27686Orientation.signs 3 0x75a1a471a341))).map Grid.toRows)
private def box27686_25_gram698_run0 : Option (Grid 12) := box27686_25_gram698_run0Rows.map Grid.ofRows
private theorem box27686_25_gram698_run0_eq : (box27686_25_gram694_right.bind (run row27686Orientation.signs 3 0x75a1a471a341)) = box27686_25_gram698_run0 := by decide +kernel

private theorem box27686_25_gram698_run : box27686_25_gram694_right.bind (run row27686Orientation.signs 3 0x75a1a471a341) = box27686_25_gram698_run0 :=
  box27686_25_gram698_run0_eq

private def box27686_25_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram698_run0 0 0 3 7 (1974459048816) false).map Grid.toRows)
private def box27686_25_gram698_left : Option (Grid 12) := box27686_25_gram698_leftRows.map Grid.ofRows
private theorem box27686_25_gram698_left_eq : splitChild? row27686Orientation.signs box27686_25_gram698_run0 0 0 3 7 (1974459048816) false = box27686_25_gram698_left := by decide +kernel

private def box27686_25_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram698_run0 0 0 3 7 (1974459048816) true).map Grid.toRows)
private def box27686_25_gram698_right : Option (Grid 12) := box27686_25_gram698_rightRows.map Grid.ofRows
private theorem box27686_25_gram698_right_eq : splitChild? row27686Orientation.signs box27686_25_gram698_run0 0 0 3 7 (1974459048816) true = box27686_25_gram698_right := by decide +kernel

private def box27686_25_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram698_left.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b57382735273ba81b7815371a940b7a8b398b19875a38793b193ba8398739173817390739740b39887a3879397839873a273a07390735371a34140313270974087a3907343717031))).map Grid.toRows)
private def box27686_25_gram699_run0 : Option (Grid 12) := box27686_25_gram699_run0Rows.map Grid.ofRows
private theorem box27686_25_gram699_run0_eq : (box27686_25_gram698_left.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b57382735273ba81b7815371a940b7a8b398b19875a38793b193ba8398739173817390739740b39887a3879397839873a273a07390735371a34140313270974087a3907343717031)) = box27686_25_gram699_run0 := by decide +kernel

private def box27686_25_gram699_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram699_run0.bind (run row27686Orientation.signs 14 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b57382735273ba81))).map Grid.toRows)
private def box27686_25_gram699_run32 : Option (Grid 12) := box27686_25_gram699_run32Rows.map Grid.ofRows
private theorem box27686_25_gram699_run32_eq : (box27686_25_gram699_run0.bind (run row27686Orientation.signs 14 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b57382735273ba81)) = box27686_25_gram699_run32 := by decide +kernel

private theorem box27686_25_gram699_run : box27686_25_gram698_left.bind (run row27686Orientation.signs 46 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b57382735273ba81b7815371a940b7a8b398b19875a38793b193ba8398739173817390739740b39887a3879397839873a273a07390735371a34140313270974087a3907343717031) = box27686_25_gram699_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b57382735273ba81b7815371a940b7a8b398b19875a38793b193ba8398739173817390739740b39887a3879397839873a273a07390735371a34140313270974087a3907343717031 box27686_25_gram699_run0_eq (box27686_25_gram699_run32_eq)

def box27686_25_gram699 : Tree 12 := .close 46 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b57382735273ba81b7815371a940b7a8b398b19875a38793b193ba8398739173817390739740b39887a3879397839873a273a07390735371a34140313270974087a3907343717031
private theorem box27686_25_gram699_checked : box27686_25_gram699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram698_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram699_run (by decide +kernel)

private def box27686_25_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram698_right.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b5738273ba81b781a940b7a8b398b1988793b193ba83987352739173817390739740b39887a375a387939873a2739073a051a341503140313270974087a35073537143717031))).map Grid.toRows)
private def box27686_25_gram700_run0 : Option (Grid 12) := box27686_25_gram700_run0Rows.map Grid.ofRows
private theorem box27686_25_gram700_run0_eq : (box27686_25_gram698_right.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b5738273ba81b781a940b7a8b398b1988793b193ba83987352739173817390739740b39887a375a387939873a2739073a051a341503140313270974087a35073537143717031)) = box27686_25_gram700_run0 := by decide +kernel

private def box27686_25_gram700_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram700_run0.bind (run row27686Orientation.signs 13 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b5738273ba81))).map Grid.toRows)
private def box27686_25_gram700_run32 : Option (Grid 12) := box27686_25_gram700_run32Rows.map Grid.ofRows
private theorem box27686_25_gram700_run32_eq : (box27686_25_gram700_run0.bind (run row27686Orientation.signs 13 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b5738273ba81)) = box27686_25_gram700_run32 := by decide +kernel

private theorem box27686_25_gram700_run : box27686_25_gram698_right.bind (run row27686Orientation.signs 45 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b5738273ba81b781a940b7a8b398b1988793b193ba83987352739173817390739740b39887a375a387939873a2739073a051a341503140313270974087a35073537143717031) = box27686_25_gram700_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b5738273ba81b781a940b7a8b398b1988793b193ba83987352739173817390739740b39887a375a387939873a2739073a051a341503140313270974087a35073537143717031 box27686_25_gram700_run0_eq (box27686_25_gram700_run32_eq)

def box27686_25_gram700 : Tree 12 := .close 45 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3b5738273ba81b781a940b7a8b398b1988793b193ba83987352739173817390739740b39887a375a387939873a2739073a051a341503140313270974087a35073537143717031
private theorem box27686_25_gram700_checked : box27686_25_gram700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram698_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram700_run (by decide +kernel)

def box27686_25_gram698 : Tree 12 := .split 3 0x75a1a471a341 3 7 (1974459048816) box27686_25_gram699 box27686_25_gram700
private theorem box27686_25_gram698_checked : box27686_25_gram698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram694_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram698_run box27686_25_gram698_left_eq box27686_25_gram698_right_eq box27686_25_gram699_checked box27686_25_gram700_checked

def box27686_25_gram694 : Tree 12 := .split 16 0x9840847184a787a387938493a34140319740981080739143a471437197417031 1 10 (151801487603032) box27686_25_gram695 box27686_25_gram698
private theorem box27686_25_gram694_checked : box27686_25_gram694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram693_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram694_run box27686_25_gram694_left_eq box27686_25_gram694_right_eq box27686_25_gram695_checked box27686_25_gram698_checked

private def box27686_25_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram693_right.bind (run row27686Orientation.signs 15 0x9840849384714031981084a787a38073914387a1a471a371437197317031))).map Grid.toRows)
private def box27686_25_gram701_run0 : Option (Grid 12) := box27686_25_gram701_run0Rows.map Grid.ofRows
private theorem box27686_25_gram701_run0_eq : (box27686_25_gram693_right.bind (run row27686Orientation.signs 15 0x9840849384714031981084a787a38073914387a1a471a371437197317031)) = box27686_25_gram701_run0 := by decide +kernel

private theorem box27686_25_gram701_run : box27686_25_gram693_right.bind (run row27686Orientation.signs 15 0x9840849384714031981084a787a38073914387a1a471a371437197317031) = box27686_25_gram701_run0 :=
  box27686_25_gram701_run0_eq

private def box27686_25_gram701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram701_run0 0 0 1 10 (151801487603032) false).map Grid.toRows)
private def box27686_25_gram701_left : Option (Grid 12) := box27686_25_gram701_leftRows.map Grid.ofRows
private theorem box27686_25_gram701_left_eq : splitChild? row27686Orientation.signs box27686_25_gram701_run0 0 0 1 10 (151801487603032) false = box27686_25_gram701_left := by decide +kernel

private def box27686_25_gram701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram701_run0 0 0 1 10 (151801487603032) true).map Grid.toRows)
private def box27686_25_gram701_right : Option (Grid 12) := box27686_25_gram701_rightRows.map Grid.ofRows
private theorem box27686_25_gram701_right_eq : splitChild? row27686Orientation.signs box27686_25_gram701_run0 0 0 1 10 (151801487603032) true = box27686_25_gram701_right := by decide +kernel

private def box27686_25_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram701_left.bind (run row27686Orientation.signs 3 0xa98375a1a471))).map Grid.toRows)
private def box27686_25_gram702_run0 : Option (Grid 12) := box27686_25_gram702_run0Rows.map Grid.ofRows
private theorem box27686_25_gram702_run0_eq : (box27686_25_gram701_left.bind (run row27686Orientation.signs 3 0xa98375a1a471)) = box27686_25_gram702_run0 := by decide +kernel

private theorem box27686_25_gram702_run : box27686_25_gram701_left.bind (run row27686Orientation.signs 3 0xa98375a1a471) = box27686_25_gram702_run0 :=
  box27686_25_gram702_run0_eq

private def box27686_25_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram702_run0 0 0 3 7 (1974459048816) false).map Grid.toRows)
private def box27686_25_gram702_left : Option (Grid 12) := box27686_25_gram702_leftRows.map Grid.ofRows
private theorem box27686_25_gram702_left_eq : splitChild? row27686Orientation.signs box27686_25_gram702_run0 0 0 3 7 (1974459048816) false = box27686_25_gram702_left := by decide +kernel

private def box27686_25_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram702_run0 0 0 3 7 (1974459048816) true).map Grid.toRows)
private def box27686_25_gram702_right : Option (Grid 12) := box27686_25_gram702_rightRows.map Grid.ofRows
private theorem box27686_25_gram702_right_eq : splitChild? row27686Orientation.signs box27686_25_gram702_run0 0 0 3 7 (1974459048816) true = box27686_25_gram702_right := by decide +kernel

private def box27686_25_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram702_left.bind (run row27686Orientation.signs 32 0x86b996b861a59671a621862186b996b861a576539671a62186216321a9409740914086b961a59873827391738173907376539671a62163219740914061a58793987391739073a621974061a590737653a62161a5a621974061a5a62161a5a653635253716320605287a375a3a27352732173a073a341503140313270537143717031))).map Grid.toRows)
private def box27686_25_gram703_run0 : Option (Grid 12) := box27686_25_gram703_run0Rows.map Grid.ofRows
private theorem box27686_25_gram703_run0_eq : (box27686_25_gram702_left.bind (run row27686Orientation.signs 32 0x86b996b861a59671a621862186b996b861a576539671a62186216321a9409740914086b961a59873827391738173907376539671a62163219740914061a58793987391739073a621974061a590737653a62161a5a621974061a5a62161a5a653635253716320605287a375a3a27352732173a073a341503140313270537143717031)) = box27686_25_gram703_run0 := by decide +kernel

private def box27686_25_gram703_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram703_run0.bind (run row27686Orientation.signs 32 0x86b996b861a59671a621862186b996b861a576539671a62186216321a9409740914086b961a59873827391738173907376539671a62163219740914061a587939873))).map Grid.toRows)
private def box27686_25_gram703_run32 : Option (Grid 12) := box27686_25_gram703_run32Rows.map Grid.ofRows
private theorem box27686_25_gram703_run32_eq : (box27686_25_gram703_run0.bind (run row27686Orientation.signs 32 0x86b996b861a59671a621862186b996b861a576539671a62186216321a9409740914086b961a59873827391738173907376539671a62163219740914061a587939873)) = box27686_25_gram703_run32 := by decide +kernel

private def box27686_25_gram703_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram703_run32.bind (run row27686Orientation.signs 1 0x86b9))).map Grid.toRows)
private def box27686_25_gram703_run64 : Option (Grid 12) := box27686_25_gram703_run64Rows.map Grid.ofRows
private theorem box27686_25_gram703_run64_eq : (box27686_25_gram703_run32.bind (run row27686Orientation.signs 1 0x86b9)) = box27686_25_gram703_run64 := by decide +kernel

private theorem box27686_25_gram703_run : box27686_25_gram702_left.bind (run row27686Orientation.signs 65 0x86b996b861a59671a621862186b996b861a576539671a62186216321a9409740914086b961a59873827391738173907376539671a62163219740914061a58793987391739073a621974061a590737653a62161a5a621974061a5a62161a5a653635253716320605287a375a3a27352732173a073a341503140313270537143717031) = box27686_25_gram703_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x86b996b861a59671a621862186b996b861a576539671a62186216321a9409740914086b961a59873827391738173907376539671a62163219740914061a58793987391739073a621974061a590737653a62161a5a621974061a5a62161a5a653635253716320605287a375a3a27352732173a073a341503140313270537143717031 box27686_25_gram703_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x86b996b861a59671a621862186b996b861a576539671a62186216321a9409740914086b961a59873827391738173907376539671a62163219740914061a587939873 box27686_25_gram703_run32_eq (box27686_25_gram703_run64_eq))

private def box27686_25_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram703_run64 0 0 1 7 (-100851307866963) false).map Grid.toRows)
private def box27686_25_gram703_left : Option (Grid 12) := box27686_25_gram703_leftRows.map Grid.ofRows
private theorem box27686_25_gram703_left_eq : splitChild? row27686Orientation.signs box27686_25_gram703_run64 0 0 1 7 (-100851307866963) false = box27686_25_gram703_left := by decide +kernel

private def box27686_25_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram703_run64 0 0 1 7 (-100851307866963) true).map Grid.toRows)
private def box27686_25_gram703_right : Option (Grid 12) := box27686_25_gram703_rightRows.map Grid.ofRows
private theorem box27686_25_gram703_right_eq : splitChild? row27686Orientation.signs box27686_25_gram703_run64 0 0 1 7 (-100851307866963) true = box27686_25_gram703_right := by decide +kernel

private def box27686_25_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram703_left.bind (run row27686Orientation.signs 32 0x926592a39673957352737692956263525371962192a03270a9409740914096b861a575a392a390a3a983a27352732173a073914375a1a471a3716371537143717031a6218621))).map Grid.toRows)
private def box27686_25_gram704_run0 : Option (Grid 12) := box27686_25_gram704_run0Rows.map Grid.ofRows
private theorem box27686_25_gram704_run0_eq : (box27686_25_gram703_left.bind (run row27686Orientation.signs 32 0x926592a39673957352737692956263525371962192a03270a9409740914096b861a575a392a390a3a983a27352732173a073914375a1a471a3716371537143717031a6218621)) = box27686_25_gram704_run0 := by decide +kernel

private def box27686_25_gram704_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram704_run0.bind (run row27686Orientation.signs 3 0x926592a39673))).map Grid.toRows)
private def box27686_25_gram704_run32 : Option (Grid 12) := box27686_25_gram704_run32Rows.map Grid.ofRows
private theorem box27686_25_gram704_run32_eq : (box27686_25_gram704_run0.bind (run row27686Orientation.signs 3 0x926592a39673)) = box27686_25_gram704_run32 := by decide +kernel

private theorem box27686_25_gram704_run : box27686_25_gram703_left.bind (run row27686Orientation.signs 35 0x926592a39673957352737692956263525371962192a03270a9409740914096b861a575a392a390a3a983a27352732173a073914375a1a471a3716371537143717031a6218621) = box27686_25_gram704_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x926592a39673957352737692956263525371962192a03270a9409740914096b861a575a392a390a3a983a27352732173a073914375a1a471a3716371537143717031a6218621 box27686_25_gram704_run0_eq (box27686_25_gram704_run32_eq)

def box27686_25_gram704 : Tree 12 := .close 35 0x926592a39673957352737692956263525371962192a03270a9409740914096b861a575a392a390a3a983a27352732173a073914375a1a471a3716371537143717031a6218621
private theorem box27686_25_gram704_checked : box27686_25_gram704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram703_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram704_run (by decide +kernel)

private def box27686_25_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram703_right.bind (run row27686Orientation.signs 24 0x52969673957352737692635292a03270a940974096b875a392a390a3a983a273527375a19671a471a371637153717031))).map Grid.toRows)
private def box27686_25_gram705_run0 : Option (Grid 12) := box27686_25_gram705_run0Rows.map Grid.ofRows
private theorem box27686_25_gram705_run0_eq : (box27686_25_gram703_right.bind (run row27686Orientation.signs 24 0x52969673957352737692635292a03270a940974096b875a392a390a3a983a273527375a19671a471a371637153717031)) = box27686_25_gram705_run0 := by decide +kernel

private theorem box27686_25_gram705_run : box27686_25_gram703_right.bind (run row27686Orientation.signs 24 0x52969673957352737692635292a03270a940974096b875a392a390a3a983a273527375a19671a471a371637153717031) = box27686_25_gram705_run0 :=
  box27686_25_gram705_run0_eq

def box27686_25_gram705 : Tree 12 := .close 24 0x52969673957352737692635292a03270a940974096b875a392a390a3a983a273527375a19671a471a371637153717031
private theorem box27686_25_gram705_checked : box27686_25_gram705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram703_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram705_run (by decide +kernel)

def box27686_25_gram703 : Tree 12 := .split 65 0x86b996b861a59671a621862186b996b861a576539671a62186216321a9409740914086b961a59873827391738173907376539671a62163219740914061a58793987391739073a621974061a590737653a62161a5a621974061a5a62161a5a653635253716320605287a375a3a27352732173a073a341503140313270537143717031 1 7 (-100851307866963) box27686_25_gram704 box27686_25_gram705
private theorem box27686_25_gram703_checked : box27686_25_gram703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram702_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram703_run box27686_25_gram703_left_eq box27686_25_gram703_right_eq box27686_25_gram704_checked box27686_25_gram705_checked

private def box27686_25_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram702_right.bind (run row27686Orientation.signs 3 0x637232707031))).map Grid.toRows)
private def box27686_25_gram706_run0 : Option (Grid 12) := box27686_25_gram706_run0Rows.map Grid.ofRows
private theorem box27686_25_gram706_run0_eq : (box27686_25_gram702_right.bind (run row27686Orientation.signs 3 0x637232707031)) = box27686_25_gram706_run0 := by decide +kernel

private theorem box27686_25_gram706_run : box27686_25_gram702_right.bind (run row27686Orientation.signs 3 0x637232707031) = box27686_25_gram706_run0 :=
  box27686_25_gram706_run0_eq

private def box27686_25_gram706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram706_run0 0 0 1 7 (-100851307866963) false).map Grid.toRows)
private def box27686_25_gram706_left : Option (Grid 12) := box27686_25_gram706_leftRows.map Grid.ofRows
private theorem box27686_25_gram706_left_eq : splitChild? row27686Orientation.signs box27686_25_gram706_run0 0 0 1 7 (-100851307866963) false = box27686_25_gram706_left := by decide +kernel

private def box27686_25_gram706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram706_run0 0 0 1 7 (-100851307866963) true).map Grid.toRows)
private def box27686_25_gram706_right : Option (Grid 12) := box27686_25_gram706_rightRows.map Grid.ofRows
private theorem box27686_25_gram706_right_eq : splitChild? row27686Orientation.signs box27686_25_gram706_run0 0 0 1 7 (-100851307866963) true = box27686_25_gram706_right := by decide +kernel

private def box27686_25_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram706_left.bind (run row27686Orientation.signs 32 0x529696a592a39573a2735273a62192a032a09670a940974061a590a3a9832173a073a653635260525371a34140313270a940a2735273a073765375a1a471a371537143717031))).map Grid.toRows)
private def box27686_25_gram707_run0 : Option (Grid 12) := box27686_25_gram707_run0Rows.map Grid.ofRows
private theorem box27686_25_gram707_run0_eq : (box27686_25_gram706_left.bind (run row27686Orientation.signs 32 0x529696a592a39573a2735273a62192a032a09670a940974061a590a3a9832173a073a653635260525371a34140313270a940a2735273a073765375a1a471a371537143717031)) = box27686_25_gram707_run0 := by decide +kernel

private def box27686_25_gram707_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram707_run0.bind (run row27686Orientation.signs 3 0x529696a592a3))).map Grid.toRows)
private def box27686_25_gram707_run32 : Option (Grid 12) := box27686_25_gram707_run32Rows.map Grid.ofRows
private theorem box27686_25_gram707_run32_eq : (box27686_25_gram707_run0.bind (run row27686Orientation.signs 3 0x529696a592a3)) = box27686_25_gram707_run32 := by decide +kernel

private theorem box27686_25_gram707_run : box27686_25_gram706_left.bind (run row27686Orientation.signs 35 0x529696a592a39573a2735273a62192a032a09670a940974061a590a3a9832173a073a653635260525371a34140313270a940a2735273a073765375a1a471a371537143717031) = box27686_25_gram707_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x529696a592a39573a2735273a62192a032a09670a940974061a590a3a9832173a073a653635260525371a34140313270a940a2735273a073765375a1a471a371537143717031 box27686_25_gram707_run0_eq (box27686_25_gram707_run32_eq)

def box27686_25_gram707 : Tree 12 := .close 35 0x529696a592a39573a2735273a62192a032a09670a940974061a590a3a9832173a073a653635260525371a34140313270a940a2735273a073765375a1a471a371537143717031
private theorem box27686_25_gram707_checked : box27686_25_gram707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram706_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram707_run (by decide +kernel)

private def box27686_25_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram706_right.bind (run row27686Orientation.signs 32 0x529696a59573a621a9409740961061a575a392a390a3a983a27352732173a6536352605253715031403192a03270a9405273a07375a1a471a371537143717031))).map Grid.toRows)
private def box27686_25_gram708_run0 : Option (Grid 12) := box27686_25_gram708_run0Rows.map Grid.ofRows
private theorem box27686_25_gram708_run0_eq : (box27686_25_gram706_right.bind (run row27686Orientation.signs 32 0x529696a59573a621a9409740961061a575a392a390a3a983a27352732173a6536352605253715031403192a03270a9405273a07375a1a471a371537143717031)) = box27686_25_gram708_run0 := by decide +kernel

private theorem box27686_25_gram708_run : box27686_25_gram706_right.bind (run row27686Orientation.signs 32 0x529696a59573a621a9409740961061a575a392a390a3a983a27352732173a6536352605253715031403192a03270a9405273a07375a1a471a371537143717031) = box27686_25_gram708_run0 :=
  box27686_25_gram708_run0_eq

def box27686_25_gram708 : Tree 12 := .close 32 0x529696a59573a621a9409740961061a575a392a390a3a983a27352732173a6536352605253715031403192a03270a9405273a07375a1a471a371537143717031
private theorem box27686_25_gram708_checked : box27686_25_gram708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram706_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram708_run (by decide +kernel)

def box27686_25_gram706 : Tree 12 := .split 3 0x637232707031 1 7 (-100851307866963) box27686_25_gram707 box27686_25_gram708
private theorem box27686_25_gram706_checked : box27686_25_gram706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram702_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram706_run box27686_25_gram706_left_eq box27686_25_gram706_right_eq box27686_25_gram707_checked box27686_25_gram708_checked

def box27686_25_gram702 : Tree 12 := .split 3 0xa98375a1a471 3 7 (1974459048816) box27686_25_gram703 box27686_25_gram706
private theorem box27686_25_gram702_checked : box27686_25_gram702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram701_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram702_run box27686_25_gram702_left_eq box27686_25_gram702_right_eq box27686_25_gram703_checked box27686_25_gram706_checked

private def box27686_25_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram701_right.bind (run row27686Orientation.signs 9 0xa94075a3a05150315371a341507375a1a471))).map Grid.toRows)
private def box27686_25_gram709_run0 : Option (Grid 12) := box27686_25_gram709_run0Rows.map Grid.ofRows
private theorem box27686_25_gram709_run0_eq : (box27686_25_gram701_right.bind (run row27686Orientation.signs 9 0xa94075a3a05150315371a341507375a1a471)) = box27686_25_gram709_run0 := by decide +kernel

private theorem box27686_25_gram709_run : box27686_25_gram701_right.bind (run row27686Orientation.signs 9 0xa94075a3a05150315371a341507375a1a471) = box27686_25_gram709_run0 :=
  box27686_25_gram709_run0_eq

private def box27686_25_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram709_run0 0 0 3 7 (1974459048816) false).map Grid.toRows)
private def box27686_25_gram709_left : Option (Grid 12) := box27686_25_gram709_leftRows.map Grid.ofRows
private theorem box27686_25_gram709_left_eq : splitChild? row27686Orientation.signs box27686_25_gram709_run0 0 0 3 7 (1974459048816) false = box27686_25_gram709_left := by decide +kernel

private def box27686_25_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram709_run0 0 0 3 7 (1974459048816) true).map Grid.toRows)
private def box27686_25_gram709_right : Option (Grid 12) := box27686_25_gram709_rightRows.map Grid.ofRows
private theorem box27686_25_gram709_right_eq : splitChild? row27686Orientation.signs box27686_25_gram709_run0 0 0 3 7 (1974459048816) true = box27686_25_gram709_right := by decide +kernel

private def box27686_25_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram709_left.bind (run row27686Orientation.signs 32 0x8162869196818261862186b996b898b661a5967376929671a6218621632186b996b861a592a3a27382738173217387a19671a621862192a032a0a9409740914061a5a67590a39873a2738273917381732173a6537692635287a1537192a032a0a9409740632087a375a392a390a3a27352738173605287a15371a34140313270a94087a375a390a35273a0735371437170313270))).map Grid.toRows)
private def box27686_25_gram710_run0 : Option (Grid 12) := box27686_25_gram710_run0Rows.map Grid.ofRows
private theorem box27686_25_gram710_run0_eq : (box27686_25_gram709_left.bind (run row27686Orientation.signs 32 0x8162869196818261862186b996b898b661a5967376929671a6218621632186b996b861a592a3a27382738173217387a19671a621862192a032a0a9409740914061a5a67590a39873a2738273917381732173a6537692635287a1537192a032a0a9409740632087a375a392a390a3a27352738173605287a15371a34140313270a94087a375a390a35273a0735371437170313270)) = box27686_25_gram710_run0 := by decide +kernel

private def box27686_25_gram710_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram710_run0.bind (run row27686Orientation.signs 32 0x8162869196818261862186b996b898b661a5967376929671a6218621632186b996b861a592a3a27382738173217387a19671a621862192a032a0a9409740914061a5a67590a39873a2738273917381732173a653))).map Grid.toRows)
private def box27686_25_gram710_run32 : Option (Grid 12) := box27686_25_gram710_run32Rows.map Grid.ofRows
private theorem box27686_25_gram710_run32_eq : (box27686_25_gram710_run0.bind (run row27686Orientation.signs 32 0x8162869196818261862186b996b898b661a5967376929671a6218621632186b996b861a592a3a27382738173217387a19671a621862192a032a0a9409740914061a5a67590a39873a2738273917381732173a653)) = box27686_25_gram710_run32 := by decide +kernel

private def box27686_25_gram710_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram710_run32.bind (run row27686Orientation.signs 10 0x8162869196818261862186b996b898b661a59673))).map Grid.toRows)
private def box27686_25_gram710_run64 : Option (Grid 12) := box27686_25_gram710_run64Rows.map Grid.ofRows
private theorem box27686_25_gram710_run64_eq : (box27686_25_gram710_run32.bind (run row27686Orientation.signs 10 0x8162869196818261862186b996b898b661a59673)) = box27686_25_gram710_run64 := by decide +kernel

private theorem box27686_25_gram710_run : box27686_25_gram709_left.bind (run row27686Orientation.signs 74 0x8162869196818261862186b996b898b661a5967376929671a6218621632186b996b861a592a3a27382738173217387a19671a621862192a032a0a9409740914061a5a67590a39873a2738273917381732173a6537692635287a1537192a032a0a9409740632087a375a392a390a3a27352738173605287a15371a34140313270a94087a375a390a35273a0735371437170313270) = box27686_25_gram710_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x8162869196818261862186b996b898b661a5967376929671a6218621632186b996b861a592a3a27382738173217387a19671a621862192a032a0a9409740914061a5a67590a39873a2738273917381732173a6537692635287a1537192a032a0a9409740632087a375a392a390a3a27352738173605287a15371a34140313270a94087a375a390a35273a0735371437170313270 box27686_25_gram710_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x8162869196818261862186b996b898b661a5967376929671a6218621632186b996b861a592a3a27382738173217387a19671a621862192a032a0a9409740914061a5a67590a39873a2738273917381732173a653 box27686_25_gram710_run32_eq (box27686_25_gram710_run64_eq))

def box27686_25_gram710 : Tree 12 := .close 74 0x8162869196818261862186b996b898b661a5967376929671a6218621632186b996b861a592a3a27382738173217387a19671a621862192a032a0a9409740914061a5a67590a39873a2738273917381732173a6537692635287a1537192a032a0a9409740632087a375a392a390a3a27352738173605287a15371a34140313270a94087a375a390a35273a0735371437170313270
private theorem box27686_25_gram710_checked : box27686_25_gram710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram709_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram710_run (by decide +kernel)

private def box27686_25_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram709_right.bind (run row27686Orientation.signs 32 0x52969683632186b996b895b661a59673b573957376929671a6218621632186b961a592a39671a621a94097409140b39861a590a3b78398738273527391738173a65376926352537192a0a94097406320a675b79487a392a390a3a27352732173a0736052a341503140313270a94075a390a35273a07363715371437170313270))).map Grid.toRows)
private def box27686_25_gram711_run0 : Option (Grid 12) := box27686_25_gram711_run0Rows.map Grid.ofRows
private theorem box27686_25_gram711_run0_eq : (box27686_25_gram709_right.bind (run row27686Orientation.signs 32 0x52969683632186b996b895b661a59673b573957376929671a6218621632186b961a592a39671a621a94097409140b39861a590a3b78398738273527391738173a65376926352537192a0a94097406320a675b79487a392a390a3a27352732173a0736052a341503140313270a94075a390a35273a07363715371437170313270)) = box27686_25_gram711_run0 := by decide +kernel

private def box27686_25_gram711_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram711_run0.bind (run row27686Orientation.signs 32 0x52969683632186b996b895b661a59673b573957376929671a6218621632186b961a592a39671a621a94097409140b39861a590a3b78398738273527391738173))).map Grid.toRows)
private def box27686_25_gram711_run32 : Option (Grid 12) := box27686_25_gram711_run32Rows.map Grid.ofRows
private theorem box27686_25_gram711_run32_eq : (box27686_25_gram711_run0.bind (run row27686Orientation.signs 32 0x52969683632186b996b895b661a59673b573957376929671a6218621632186b961a592a39671a621a94097409140b39861a590a3b78398738273527391738173)) = box27686_25_gram711_run32 := by decide +kernel

private theorem box27686_25_gram711_run : box27686_25_gram709_right.bind (run row27686Orientation.signs 64 0x52969683632186b996b895b661a59673b573957376929671a6218621632186b961a592a39671a621a94097409140b39861a590a3b78398738273527391738173a65376926352537192a0a94097406320a675b79487a392a390a3a27352732173a0736052a341503140313270a94075a390a35273a07363715371437170313270) = box27686_25_gram711_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x52969683632186b996b895b661a59673b573957376929671a6218621632186b961a592a39671a621a94097409140b39861a590a3b78398738273527391738173a65376926352537192a0a94097406320a675b79487a392a390a3a27352732173a0736052a341503140313270a94075a390a35273a07363715371437170313270 box27686_25_gram711_run0_eq (box27686_25_gram711_run32_eq)

def box27686_25_gram711 : Tree 12 := .close 64 0x52969683632186b996b895b661a59673b573957376929671a6218621632186b961a592a39671a621a94097409140b39861a590a3b78398738273527391738173a65376926352537192a0a94097406320a675b79487a392a390a3a27352732173a0736052a341503140313270a94075a390a35273a07363715371437170313270
private theorem box27686_25_gram711_checked : box27686_25_gram711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram709_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram711_run (by decide +kernel)

def box27686_25_gram709 : Tree 12 := .split 9 0xa94075a3a05150315371a341507375a1a471 3 7 (1974459048816) box27686_25_gram710 box27686_25_gram711
private theorem box27686_25_gram709_checked : box27686_25_gram709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram701_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram709_run box27686_25_gram709_left_eq box27686_25_gram709_right_eq box27686_25_gram710_checked box27686_25_gram711_checked

def box27686_25_gram701 : Tree 12 := .split 15 0x9840849384714031981084a787a38073914387a1a471a371437197317031 1 10 (151801487603032) box27686_25_gram702 box27686_25_gram709
private theorem box27686_25_gram701_checked : box27686_25_gram701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram693_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram701_run box27686_25_gram701_left_eq box27686_25_gram701_right_eq box27686_25_gram702_checked box27686_25_gram709_checked

def box27686_25_gram693 : Tree 12 := .split 5 0x87a3a341403191434371 1 7 (-106521794291262) box27686_25_gram694 box27686_25_gram701
theorem box27686_25_gram693_checked : box27686_25_gram693.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram692_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram693_run box27686_25_gram693_left_eq box27686_25_gram693_right_eq box27686_25_gram694_checked box27686_25_gram701_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
