module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_6_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram679_left.bind (run row27686Orientation.signs 2 0x437575a3))).map Grid.toRows)
private def box27686_6_gram680_run0 : Option (Grid 12) := box27686_6_gram680_run0Rows.map Grid.ofRows
private theorem box27686_6_gram680_run0_eq : (box27686_6_gram679_left.bind (run row27686Orientation.signs 2 0x437575a3)) = box27686_6_gram680_run0 := by decide +kernel

private theorem box27686_6_gram680_run : box27686_6_gram679_left.bind (run row27686Orientation.signs 2 0x437575a3) = box27686_6_gram680_run0 :=
  box27686_6_gram680_run0_eq

private def box27686_6_gram680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram680_run0 0 0 1 7 (-87423006527693) false).map Grid.toRows)
private def box27686_6_gram680_left : Option (Grid 12) := box27686_6_gram680_leftRows.map Grid.ofRows
private theorem box27686_6_gram680_left_eq : splitChild? row27686Orientation.signs box27686_6_gram680_run0 0 0 1 7 (-87423006527693) false = box27686_6_gram680_left := by decide +kernel

private def box27686_6_gram680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram680_run0 0 0 1 7 (-87423006527693) true).map Grid.toRows)
private def box27686_6_gram680_right : Option (Grid 12) := box27686_6_gram680_rightRows.map Grid.ofRows
private theorem box27686_6_gram680_right_eq : splitChild? row27686Orientation.signs box27686_6_gram680_run0 0 0 1 7 (-87423006527693) true = box27686_6_gram680_right := by decide +kernel

private def box27686_6_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram680_left.bind (run row27686Orientation.signs 5 0x9541a931914343717031))).map Grid.toRows)
private def box27686_6_gram681_run0 : Option (Grid 12) := box27686_6_gram681_run0Rows.map Grid.ofRows
private theorem box27686_6_gram681_run0_eq : (box27686_6_gram680_left.bind (run row27686Orientation.signs 5 0x9541a931914343717031)) = box27686_6_gram681_run0 := by decide +kernel

private theorem box27686_6_gram681_run : box27686_6_gram680_left.bind (run row27686Orientation.signs 5 0x9541a931914343717031) = box27686_6_gram681_run0 :=
  box27686_6_gram681_run0_eq

private def box27686_6_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram681_run0 0 0 1 10 (181549328355761) false).map Grid.toRows)
private def box27686_6_gram681_left : Option (Grid 12) := box27686_6_gram681_leftRows.map Grid.ofRows
private theorem box27686_6_gram681_left_eq : splitChild? row27686Orientation.signs box27686_6_gram681_run0 0 0 1 10 (181549328355761) false = box27686_6_gram681_left := by decide +kernel

private def box27686_6_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram681_run0 0 0 1 10 (181549328355761) true).map Grid.toRows)
private def box27686_6_gram681_right : Option (Grid 12) := box27686_6_gram681_rightRows.map Grid.ofRows
private theorem box27686_6_gram681_right_eq : splitChild? row27686Orientation.signs box27686_6_gram681_run0 0 0 1 10 (181549328355761) true = box27686_6_gram681_right := by decide +kernel

private def box27686_6_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram681_left.bind (run row27686Orientation.signs 6 0x98a3a940a051a3415073a471))).map Grid.toRows)
private def box27686_6_gram682_run0 : Option (Grid 12) := box27686_6_gram682_run0Rows.map Grid.ofRows
private theorem box27686_6_gram682_run0_eq : (box27686_6_gram681_left.bind (run row27686Orientation.signs 6 0x98a3a940a051a3415073a471)) = box27686_6_gram682_run0 := by decide +kernel

private theorem box27686_6_gram682_run : box27686_6_gram681_left.bind (run row27686Orientation.signs 6 0x98a3a940a051a3415073a471) = box27686_6_gram682_run0 :=
  box27686_6_gram682_run0_eq

private def box27686_6_gram682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram682_run0 0 0 3 7 (23933542475792) false).map Grid.toRows)
private def box27686_6_gram682_left : Option (Grid 12) := box27686_6_gram682_leftRows.map Grid.ofRows
private theorem box27686_6_gram682_left_eq : splitChild? row27686Orientation.signs box27686_6_gram682_run0 0 0 3 7 (23933542475792) false = box27686_6_gram682_left := by decide +kernel

private def box27686_6_gram682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram682_run0 0 0 3 7 (23933542475792) true).map Grid.toRows)
private def box27686_6_gram682_right : Option (Grid 12) := box27686_6_gram682_rightRows.map Grid.ofRows
private theorem box27686_6_gram682_right_eq : splitChild? row27686Orientation.signs box27686_6_gram682_run0 0 0 3 7 (23933542475792) true = box27686_6_gram682_right := by decide +kernel

private def box27686_6_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram682_left.bind (run row27686Orientation.signs 9 0x98408493984084938073403184a787a34371))).map Grid.toRows)
private def box27686_6_gram683_run0 : Option (Grid 12) := box27686_6_gram683_run0Rows.map Grid.ofRows
private theorem box27686_6_gram683_run0_eq : (box27686_6_gram682_left.bind (run row27686Orientation.signs 9 0x98408493984084938073403184a787a34371)) = box27686_6_gram683_run0 := by decide +kernel

private theorem box27686_6_gram683_run : box27686_6_gram682_left.bind (run row27686Orientation.signs 9 0x98408493984084938073403184a787a34371) = box27686_6_gram683_run0 :=
  box27686_6_gram683_run0_eq

private def box27686_6_gram683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram683_run0 0 0 1 7 (-99188796756202) false).map Grid.toRows)
private def box27686_6_gram683_left : Option (Grid 12) := box27686_6_gram683_leftRows.map Grid.ofRows
private theorem box27686_6_gram683_left_eq : splitChild? row27686Orientation.signs box27686_6_gram683_run0 0 0 1 7 (-99188796756202) false = box27686_6_gram683_left := by decide +kernel

private def box27686_6_gram683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram683_run0 0 0 1 7 (-99188796756202) true).map Grid.toRows)
private def box27686_6_gram683_right : Option (Grid 12) := box27686_6_gram683_rightRows.map Grid.ofRows
private theorem box27686_6_gram683_right_eq : splitChild? row27686Orientation.signs box27686_6_gram683_run0 0 0 1 7 (-99188796756202) true = box27686_6_gram683_right := by decide +kernel

private def box27686_6_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram683_left.bind (run row27686Orientation.signs 32 0xb753b562b732b7a8b265b2a3b783b5735273b762ba325371b39852b6b265b2a38793b7839873b5739740b7a8b39875a38793b78398735273907353719740b39887a375a387939873a2739073a341403132709840974084a787a384938073a471a3715371437197417031))).map Grid.toRows)
private def box27686_6_gram684_run0 : Option (Grid 12) := box27686_6_gram684_run0Rows.map Grid.ofRows
private theorem box27686_6_gram684_run0_eq : (box27686_6_gram683_left.bind (run row27686Orientation.signs 32 0xb753b562b732b7a8b265b2a3b783b5735273b762ba325371b39852b6b265b2a38793b7839873b5739740b7a8b39875a38793b78398735273907353719740b39887a375a387939873a2739073a341403132709840974084a787a384938073a471a3715371437197417031)) = box27686_6_gram684_run0 := by decide +kernel

private def box27686_6_gram684_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram684_run0.bind (run row27686Orientation.signs 21 0xb753b562b732b7a8b265b2a3b783b5735273b762ba325371b39852b6b265b2a38793b7839873b5739740))).map Grid.toRows)
private def box27686_6_gram684_run32 : Option (Grid 12) := box27686_6_gram684_run32Rows.map Grid.ofRows
private theorem box27686_6_gram684_run32_eq : (box27686_6_gram684_run0.bind (run row27686Orientation.signs 21 0xb753b562b732b7a8b265b2a3b783b5735273b762ba325371b39852b6b265b2a38793b7839873b5739740)) = box27686_6_gram684_run32 := by decide +kernel

private theorem box27686_6_gram684_run : box27686_6_gram683_left.bind (run row27686Orientation.signs 53 0xb753b562b732b7a8b265b2a3b783b5735273b762ba325371b39852b6b265b2a38793b7839873b5739740b7a8b39875a38793b78398735273907353719740b39887a375a387939873a2739073a341403132709840974084a787a384938073a471a3715371437197417031) = box27686_6_gram684_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0xb753b562b732b7a8b265b2a3b783b5735273b762ba325371b39852b6b265b2a38793b7839873b5739740b7a8b39875a38793b78398735273907353719740b39887a375a387939873a2739073a341403132709840974084a787a384938073a471a3715371437197417031 box27686_6_gram684_run0_eq (box27686_6_gram684_run32_eq)

def box27686_6_gram684 : Tree 12 := .close 53 0xb753b562b732b7a8b265b2a3b783b5735273b762ba325371b39852b6b265b2a38793b7839873b5739740b7a8b39875a38793b78398735273907353719740b39887a375a387939873a2739073a341403132709840974084a787a384938073a471a3715371437197417031
private theorem box27686_6_gram684_checked : box27686_6_gram684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram683_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram684_run (by decide +kernel)

private def box27686_6_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram683_right.bind (run row27686Orientation.signs 32 0xa965a6939683957363727691a6518621a94086b996b895b661a5b5739671a651a0515031a621862186b996b861a5b78376a29671a651a62186219140b39861a576a2a62161a5a6758273a65363525371b79475a3879397839873527353719840974087a375a38493a2732173a073807363725371a34197314031327084a7914387a175a1a471637143717031))).map Grid.toRows)
private def box27686_6_gram685_run0 : Option (Grid 12) := box27686_6_gram685_run0Rows.map Grid.ofRows
private theorem box27686_6_gram685_run0_eq : (box27686_6_gram683_right.bind (run row27686Orientation.signs 32 0xa965a6939683957363727691a6518621a94086b996b895b661a5b5739671a651a0515031a621862186b996b861a5b78376a29671a651a62186219140b39861a576a2a62161a5a6758273a65363525371b79475a3879397839873527353719840974087a375a38493a2732173a073807363725371a34197314031327084a7914387a175a1a471637143717031)) = box27686_6_gram685_run0 := by decide +kernel

private def box27686_6_gram685_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram685_run0.bind (run row27686Orientation.signs 32 0xa965a6939683957363727691a6518621a94086b996b895b661a5b5739671a651a0515031a621862186b996b861a5b78376a29671a651a62186219140b39861a576a2a62161a5a6758273a653))).map Grid.toRows)
private def box27686_6_gram685_run32 : Option (Grid 12) := box27686_6_gram685_run32Rows.map Grid.ofRows
private theorem box27686_6_gram685_run32_eq : (box27686_6_gram685_run0.bind (run row27686Orientation.signs 32 0xa965a6939683957363727691a6518621a94086b996b895b661a5b5739671a651a0515031a621862186b996b861a5b78376a29671a651a62186219140b39861a576a2a62161a5a6758273a653)) = box27686_6_gram685_run32 := by decide +kernel

private def box27686_6_gram685_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram685_run32.bind (run row27686Orientation.signs 6 0xa965a6939683957363727691))).map Grid.toRows)
private def box27686_6_gram685_run64 : Option (Grid 12) := box27686_6_gram685_run64Rows.map Grid.ofRows
private theorem box27686_6_gram685_run64_eq : (box27686_6_gram685_run32.bind (run row27686Orientation.signs 6 0xa965a6939683957363727691)) = box27686_6_gram685_run64 := by decide +kernel

private theorem box27686_6_gram685_run : box27686_6_gram683_right.bind (run row27686Orientation.signs 70 0xa965a6939683957363727691a6518621a94086b996b895b661a5b5739671a651a0515031a621862186b996b861a5b78376a29671a651a62186219140b39861a576a2a62161a5a6758273a65363525371b79475a3879397839873527353719840974087a375a38493a2732173a073807363725371a34197314031327084a7914387a175a1a471637143717031) = box27686_6_gram685_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0xa965a6939683957363727691a6518621a94086b996b895b661a5b5739671a651a0515031a621862186b996b861a5b78376a29671a651a62186219140b39861a576a2a62161a5a6758273a65363525371b79475a3879397839873527353719840974087a375a38493a2732173a073807363725371a34197314031327084a7914387a175a1a471637143717031 box27686_6_gram685_run0_eq (run_from_eq row27686Orientation.signs 32 6 0xa965a6939683957363727691a6518621a94086b996b895b661a5b5739671a651a0515031a621862186b996b861a5b78376a29671a651a62186219140b39861a576a2a62161a5a6758273a653 box27686_6_gram685_run32_eq (box27686_6_gram685_run64_eq))

def box27686_6_gram685 : Tree 12 := .close 70 0xa965a6939683957363727691a6518621a94086b996b895b661a5b5739671a651a0515031a621862186b996b861a5b78376a29671a651a62186219140b39861a576a2a62161a5a6758273a65363525371b79475a3879397839873527353719840974087a375a38493a2732173a073807363725371a34197314031327084a7914387a175a1a471637143717031
private theorem box27686_6_gram685_checked : box27686_6_gram685.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram683_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram685_run (by decide +kernel)

def box27686_6_gram683 : Tree 12 := .split 9 0x98408493984084938073403184a787a34371 1 7 (-99188796756202) box27686_6_gram684 box27686_6_gram685
private theorem box27686_6_gram683_checked : box27686_6_gram683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram682_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram683_run box27686_6_gram683_left_eq box27686_6_gram683_right_eq box27686_6_gram684_checked box27686_6_gram685_checked

private def box27686_6_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram682_right.bind (run row27686Orientation.signs 10 0x84a787a3a34143a7a34143a7a34143a797a375a3))).map Grid.toRows)
private def box27686_6_gram686_run0 : Option (Grid 12) := box27686_6_gram686_run0Rows.map Grid.ofRows
private theorem box27686_6_gram686_run0_eq : (box27686_6_gram682_right.bind (run row27686Orientation.signs 10 0x84a787a3a34143a7a34143a7a34143a797a375a3)) = box27686_6_gram686_run0 := by decide +kernel

private theorem box27686_6_gram686_run : box27686_6_gram682_right.bind (run row27686Orientation.signs 10 0x84a787a3a34143a7a34143a7a34143a797a375a3) = box27686_6_gram686_run0 :=
  box27686_6_gram686_run0_eq

private def box27686_6_gram686_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram686_run0 0 0 1 7 (-99188796756202) false).map Grid.toRows)
private def box27686_6_gram686_left : Option (Grid 12) := box27686_6_gram686_leftRows.map Grid.ofRows
private theorem box27686_6_gram686_left_eq : splitChild? row27686Orientation.signs box27686_6_gram686_run0 0 0 1 7 (-99188796756202) false = box27686_6_gram686_left := by decide +kernel

private def box27686_6_gram686_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram686_run0 0 0 1 7 (-99188796756202) true).map Grid.toRows)
private def box27686_6_gram686_right : Option (Grid 12) := box27686_6_gram686_rightRows.map Grid.ofRows
private theorem box27686_6_gram686_right_eq : splitChild? row27686Orientation.signs box27686_6_gram686_run0 0 0 1 7 (-99188796756202) true = box27686_6_gram686_right := by decide +kernel

private def box27686_6_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram686_left.bind (run row27686Orientation.signs 30 0x52b6b2a3b573a273b7a8b398ba83b78398739740b3988793987352739073974087a375a38793a34140313270984097408073a4718471537143717031))).map Grid.toRows)
private def box27686_6_gram687_run0 : Option (Grid 12) := box27686_6_gram687_run0Rows.map Grid.ofRows
private theorem box27686_6_gram687_run0_eq : (box27686_6_gram686_left.bind (run row27686Orientation.signs 30 0x52b6b2a3b573a273b7a8b398ba83b78398739740b3988793987352739073974087a375a38793a34140313270984097408073a4718471537143717031)) = box27686_6_gram687_run0 := by decide +kernel

private theorem box27686_6_gram687_run : box27686_6_gram686_left.bind (run row27686Orientation.signs 30 0x52b6b2a3b573a273b7a8b398ba83b78398739740b3988793987352739073974087a375a38793a34140313270984097408073a4718471537143717031) = box27686_6_gram687_run0 :=
  box27686_6_gram687_run0_eq

def box27686_6_gram687 : Tree 12 := .close 30 0x52b6b2a3b573a273b7a8b398ba83b78398739740b3988793987352739073974087a375a38793a34140313270984097408073a4718471537143717031
private theorem box27686_6_gram687_checked : box27686_6_gram687.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram686_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram687_run (by decide +kernel)

private def box27686_6_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram686_right.bind (run row27686Orientation.signs 32 0xa965a693a9739573637295627691967197617621632192a0a9409740914096b861a5907376a29671a651a0515031a621862161a5827376a2a62161a58793a62161a59873a653635253719740a67587a375a3a2739273527321736372a34140313270984075a3849380739143a4718471537143717031))).map Grid.toRows)
private def box27686_6_gram688_run0 : Option (Grid 12) := box27686_6_gram688_run0Rows.map Grid.ofRows
private theorem box27686_6_gram688_run0_eq : (box27686_6_gram686_right.bind (run row27686Orientation.signs 32 0xa965a693a9739573637295627691967197617621632192a0a9409740914096b861a5907376a29671a651a0515031a621862161a5827376a2a62161a58793a62161a59873a653635253719740a67587a375a3a2739273527321736372a34140313270984075a3849380739143a4718471537143717031)) = box27686_6_gram688_run0 := by decide +kernel

private def box27686_6_gram688_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram688_run0.bind (run row27686Orientation.signs 27 0xa965a693a9739573637295627691967197617621632192a0a9409740914096b861a5907376a29671a651a0515031a621862161a58273))).map Grid.toRows)
private def box27686_6_gram688_run32 : Option (Grid 12) := box27686_6_gram688_run32Rows.map Grid.ofRows
private theorem box27686_6_gram688_run32_eq : (box27686_6_gram688_run0.bind (run row27686Orientation.signs 27 0xa965a693a9739573637295627691967197617621632192a0a9409740914096b861a5907376a29671a651a0515031a621862161a58273)) = box27686_6_gram688_run32 := by decide +kernel

private theorem box27686_6_gram688_run : box27686_6_gram686_right.bind (run row27686Orientation.signs 59 0xa965a693a9739573637295627691967197617621632192a0a9409740914096b861a5907376a29671a651a0515031a621862161a5827376a2a62161a58793a62161a59873a653635253719740a67587a375a3a2739273527321736372a34140313270984075a3849380739143a4718471537143717031) = box27686_6_gram688_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0xa965a693a9739573637295627691967197617621632192a0a9409740914096b861a5907376a29671a651a0515031a621862161a5827376a2a62161a58793a62161a59873a653635253719740a67587a375a3a2739273527321736372a34140313270984075a3849380739143a4718471537143717031 box27686_6_gram688_run0_eq (box27686_6_gram688_run32_eq)

def box27686_6_gram688 : Tree 12 := .close 59 0xa965a693a9739573637295627691967197617621632192a0a9409740914096b861a5907376a29671a651a0515031a621862161a5827376a2a62161a58793a62161a59873a653635253719740a67587a375a3a2739273527321736372a34140313270984075a3849380739143a4718471537143717031
private theorem box27686_6_gram688_checked : box27686_6_gram688.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram686_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram688_run (by decide +kernel)

def box27686_6_gram686 : Tree 12 := .split 10 0x84a787a3a34143a7a34143a7a34143a797a375a3 1 7 (-99188796756202) box27686_6_gram687 box27686_6_gram688
private theorem box27686_6_gram686_checked : box27686_6_gram686.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram682_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram686_run box27686_6_gram686_left_eq box27686_6_gram686_right_eq box27686_6_gram687_checked box27686_6_gram688_checked

def box27686_6_gram682 : Tree 12 := .split 6 0x98a3a940a051a3415073a471 3 7 (23933542475792) box27686_6_gram683 box27686_6_gram686
private theorem box27686_6_gram682_checked : box27686_6_gram682.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram681_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram682_run box27686_6_gram682_left_eq box27686_6_gram682_right_eq box27686_6_gram683_checked box27686_6_gram686_checked

private def box27686_6_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram681_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_6_gram689_run0 : Option (Grid 12) := box27686_6_gram689_run0Rows.map Grid.ofRows
private theorem box27686_6_gram689_run0_eq : (box27686_6_gram681_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_6_gram689_run0 := by decide +kernel

private theorem box27686_6_gram689_run : box27686_6_gram681_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_6_gram689_run0 :=
  box27686_6_gram689_run0_eq

def box27686_6_gram689 : Tree 12 := .close 1 0xa031
private theorem box27686_6_gram689_checked : box27686_6_gram689.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram681_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram689_run (by decide +kernel)

def box27686_6_gram681 : Tree 12 := .split 5 0x9541a931914343717031 1 10 (181549328355761) box27686_6_gram682 box27686_6_gram689
private theorem box27686_6_gram681_checked : box27686_6_gram681.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram680_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram681_run box27686_6_gram681_left_eq box27686_6_gram681_right_eq box27686_6_gram682_checked box27686_6_gram689_checked

private def box27686_6_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram680_right.bind (run row27686Orientation.signs 11 0x504192305471a931403143a775a3a173a471a3714371))).map Grid.toRows)
private def box27686_6_gram690_run0 : Option (Grid 12) := box27686_6_gram690_run0Rows.map Grid.ofRows
private theorem box27686_6_gram690_run0_eq : (box27686_6_gram680_right.bind (run row27686Orientation.signs 11 0x504192305471a931403143a775a3a173a471a3714371)) = box27686_6_gram690_run0 := by decide +kernel

private theorem box27686_6_gram690_run : box27686_6_gram680_right.bind (run row27686Orientation.signs 11 0x504192305471a931403143a775a3a173a471a3714371) = box27686_6_gram690_run0 :=
  box27686_6_gram690_run0_eq

private def box27686_6_gram690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram690_run0 0 0 1 10 (177046310482857) false).map Grid.toRows)
private def box27686_6_gram690_left : Option (Grid 12) := box27686_6_gram690_leftRows.map Grid.ofRows
private theorem box27686_6_gram690_left_eq : splitChild? row27686Orientation.signs box27686_6_gram690_run0 0 0 1 10 (177046310482857) false = box27686_6_gram690_left := by decide +kernel

private def box27686_6_gram690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram690_run0 0 0 1 10 (177046310482857) true).map Grid.toRows)
private def box27686_6_gram690_right : Option (Grid 12) := box27686_6_gram690_rightRows.map Grid.ofRows
private theorem box27686_6_gram690_right_eq : splitChild? row27686Orientation.signs box27686_6_gram690_run0 0 0 1 10 (177046310482857) true = box27686_6_gram690_right := by decide +kernel

private def box27686_6_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram690_left.bind (run row27686Orientation.signs 12 0x32a0a27332a0a273a341a03132a043a7a27387a1a471a051))).map Grid.toRows)
private def box27686_6_gram691_run0 : Option (Grid 12) := box27686_6_gram691_run0Rows.map Grid.ofRows
private theorem box27686_6_gram691_run0_eq : (box27686_6_gram690_left.bind (run row27686Orientation.signs 12 0x32a0a27332a0a273a341a03132a043a7a27387a1a471a051)) = box27686_6_gram691_run0 := by decide +kernel

private theorem box27686_6_gram691_run : box27686_6_gram690_left.bind (run row27686Orientation.signs 12 0x32a0a27332a0a273a341a03132a043a7a27387a1a471a051) = box27686_6_gram691_run0 :=
  box27686_6_gram691_run0_eq

private def box27686_6_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram691_run0 0 0 3 7 (23933542475792) false).map Grid.toRows)
private def box27686_6_gram691_left : Option (Grid 12) := box27686_6_gram691_leftRows.map Grid.ofRows
private theorem box27686_6_gram691_left_eq : splitChild? row27686Orientation.signs box27686_6_gram691_run0 0 0 3 7 (23933542475792) false = box27686_6_gram691_left := by decide +kernel

private def box27686_6_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram691_run0 0 0 3 7 (23933542475792) true).map Grid.toRows)
private def box27686_6_gram691_right : Option (Grid 12) := box27686_6_gram691_rightRows.map Grid.ofRows
private theorem box27686_6_gram691_right_eq : splitChild? row27686Orientation.signs box27686_6_gram691_run0 0 0 3 7 (23933542475792) true = box27686_6_gram691_right := by decide +kernel

private def box27686_6_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram691_left.bind (run row27686Orientation.signs 32 0x76a2a621213061a5a62132a061a5a273a62132a0213061a5a273a62132a0a2738273217332a0a94098409140213061a5a67587a375a380a38493a273a073a6539143635282a15371a341a031403132a0984084a743a787a375a380a3a2735273217363725371a34132a075a3a273a073807343717031))).map Grid.toRows)
private def box27686_6_gram692_run0 : Option (Grid 12) := box27686_6_gram692_run0Rows.map Grid.ofRows
private theorem box27686_6_gram692_run0_eq : (box27686_6_gram691_left.bind (run row27686Orientation.signs 32 0x76a2a621213061a5a62132a061a5a273a62132a0213061a5a273a62132a0a2738273217332a0a94098409140213061a5a67587a375a380a38493a273a073a6539143635282a15371a341a031403132a0984084a743a787a375a380a3a2735273217363725371a34132a075a3a273a073807343717031)) = box27686_6_gram692_run0 := by decide +kernel

private def box27686_6_gram692_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram692_run0.bind (run row27686Orientation.signs 27 0x76a2a621213061a5a62132a061a5a273a62132a0213061a5a273a62132a0a2738273217332a0a94098409140213061a5a67587a375a3))).map Grid.toRows)
private def box27686_6_gram692_run32 : Option (Grid 12) := box27686_6_gram692_run32Rows.map Grid.ofRows
private theorem box27686_6_gram692_run32_eq : (box27686_6_gram692_run0.bind (run row27686Orientation.signs 27 0x76a2a621213061a5a62132a061a5a273a62132a0213061a5a273a62132a0a2738273217332a0a94098409140213061a5a67587a375a3)) = box27686_6_gram692_run32 := by decide +kernel

private theorem box27686_6_gram692_run : box27686_6_gram691_left.bind (run row27686Orientation.signs 59 0x76a2a621213061a5a62132a061a5a273a62132a0213061a5a273a62132a0a2738273217332a0a94098409140213061a5a67587a375a380a38493a273a073a6539143635282a15371a341a031403132a0984084a743a787a375a380a3a2735273217363725371a34132a075a3a273a073807343717031) = box27686_6_gram692_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x76a2a621213061a5a62132a061a5a273a62132a0213061a5a273a62132a0a2738273217332a0a94098409140213061a5a67587a375a380a38493a273a073a6539143635282a15371a341a031403132a0984084a743a787a375a380a3a2735273217363725371a34132a075a3a273a073807343717031 box27686_6_gram692_run0_eq (box27686_6_gram692_run32_eq)

private def box27686_6_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram692_run32 0 0 1 7 (-75657216299185) false).map Grid.toRows)
private def box27686_6_gram692_left : Option (Grid 12) := box27686_6_gram692_leftRows.map Grid.ofRows
private theorem box27686_6_gram692_left_eq : splitChild? row27686Orientation.signs box27686_6_gram692_run32 0 0 1 7 (-75657216299185) false = box27686_6_gram692_left := by decide +kernel

private def box27686_6_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram692_run32 0 0 1 7 (-75657216299185) true).map Grid.toRows)
private def box27686_6_gram692_right : Option (Grid 12) := box27686_6_gram692_rightRows.map Grid.ofRows
private theorem box27686_6_gram692_right_eq : splitChild? row27686Orientation.signs box27686_6_gram692_run32 0 0 1 7 (-75657216299185) true = box27686_6_gram692_right := by decide +kernel

private def box27686_6_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram692_left.bind (run row27686Orientation.signs 32 0x769396739753769263729762956276919671762192a032a0a940974096b861a575a392a390a39873a27352739143a051a34150314031a621862132a0a9409840974043a761a52173a073a4718471637153714371a65197417031))).map Grid.toRows)
private def box27686_6_gram693_run0 : Option (Grid 12) := box27686_6_gram693_run0Rows.map Grid.ofRows
private theorem box27686_6_gram693_run0_eq : (box27686_6_gram692_left.bind (run row27686Orientation.signs 32 0x769396739753769263729762956276919671762192a032a0a940974096b861a575a392a390a39873a27352739143a051a34150314031a621862132a0a9409840974043a761a52173a073a4718471637153714371a65197417031)) = box27686_6_gram693_run0 := by decide +kernel

private def box27686_6_gram693_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram693_run0.bind (run row27686Orientation.signs 13 0x769396739753769263729762956276919671762192a032a0a940))).map Grid.toRows)
private def box27686_6_gram693_run32 : Option (Grid 12) := box27686_6_gram693_run32Rows.map Grid.ofRows
private theorem box27686_6_gram693_run32_eq : (box27686_6_gram693_run0.bind (run row27686Orientation.signs 13 0x769396739753769263729762956276919671762192a032a0a940)) = box27686_6_gram693_run32 := by decide +kernel

private theorem box27686_6_gram693_run : box27686_6_gram692_left.bind (run row27686Orientation.signs 45 0x769396739753769263729762956276919671762192a032a0a940974096b861a575a392a390a39873a27352739143a051a34150314031a621862132a0a9409840974043a761a52173a073a4718471637153714371a65197417031) = box27686_6_gram693_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x769396739753769263729762956276919671762192a032a0a940974096b861a575a392a390a39873a27352739143a051a34150314031a621862132a0a9409840974043a761a52173a073a4718471637153714371a65197417031 box27686_6_gram693_run0_eq (box27686_6_gram693_run32_eq)

def box27686_6_gram693 : Tree 12 := .close 45 0x769396739753769263729762956276919671762192a032a0a940974096b861a575a392a390a39873a27352739143a051a34150314031a621862132a0a9409840974043a761a52173a073a4718471637153714371a65197417031
private theorem box27686_6_gram693_checked : box27686_6_gram693.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram692_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram693_run (by decide +kernel)

private def box27686_6_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram692_right.bind (run row27686Orientation.signs 32 0x769196719761974197317621914096b898b661a5a67575a390a3a6932173a07391436352967153719741a341973140318621762132a0a940984091402130321043a761a5a67575a390a380a38493a2738273527381732173a0738073914387a1a4718471a3716371537143717031))).map Grid.toRows)
private def box27686_6_gram694_run0 : Option (Grid 12) := box27686_6_gram694_run0Rows.map Grid.ofRows
private theorem box27686_6_gram694_run0_eq : (box27686_6_gram692_right.bind (run row27686Orientation.signs 32 0x769196719761974197317621914096b898b661a5a67575a390a3a6932173a07391436352967153719741a341973140318621762132a0a940984091402130321043a761a5a67575a390a380a38493a2738273527381732173a0738073914387a1a4718471a3716371537143717031)) = box27686_6_gram694_run0 := by decide +kernel

private def box27686_6_gram694_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram694_run0.bind (run row27686Orientation.signs 23 0x769196719761974197317621914096b898b661a5a67575a390a3a6932173a07391436352967153719741a3419731))).map Grid.toRows)
private def box27686_6_gram694_run32 : Option (Grid 12) := box27686_6_gram694_run32Rows.map Grid.ofRows
private theorem box27686_6_gram694_run32_eq : (box27686_6_gram694_run0.bind (run row27686Orientation.signs 23 0x769196719761974197317621914096b898b661a5a67575a390a3a6932173a07391436352967153719741a3419731)) = box27686_6_gram694_run32 := by decide +kernel

private theorem box27686_6_gram694_run : box27686_6_gram692_right.bind (run row27686Orientation.signs 55 0x769196719761974197317621914096b898b661a5a67575a390a3a6932173a07391436352967153719741a341973140318621762132a0a940984091402130321043a761a5a67575a390a380a38493a2738273527381732173a0738073914387a1a4718471a3716371537143717031) = box27686_6_gram694_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x769196719761974197317621914096b898b661a5a67575a390a3a6932173a07391436352967153719741a341973140318621762132a0a940984091402130321043a761a5a67575a390a380a38493a2738273527381732173a0738073914387a1a4718471a3716371537143717031 box27686_6_gram694_run0_eq (box27686_6_gram694_run32_eq)

def box27686_6_gram694 : Tree 12 := .close 55 0x769196719761974197317621914096b898b661a5a67575a390a3a6932173a07391436352967153719741a341973140318621762132a0a940984091402130321043a761a5a67575a390a380a38493a2738273527381732173a0738073914387a1a4718471a3716371537143717031
private theorem box27686_6_gram694_checked : box27686_6_gram694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram692_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram694_run (by decide +kernel)

def box27686_6_gram692 : Tree 12 := .split 59 0x76a2a621213061a5a62132a061a5a273a62132a0213061a5a273a62132a0a2738273217332a0a94098409140213061a5a67587a375a380a38493a273a073a6539143635282a15371a341a031403132a0984084a743a787a375a380a3a2735273217363725371a34132a075a3a273a073807343717031 1 7 (-75657216299185) box27686_6_gram693 box27686_6_gram694
private theorem box27686_6_gram692_checked : box27686_6_gram692.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram691_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram692_run box27686_6_gram692_left_eq box27686_6_gram692_right_eq box27686_6_gram693_checked box27686_6_gram694_checked

private def box27686_6_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram691_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62132a061a5a27382732173a62132a061a5a273217382a1a62132a0984061a5a62161a5a621914061a5a67575a380a3a273217332a087a3a27332a0a273a65363525371a341403132a084a743a787a375a3a273527363725371a051a3415041403132a043a775a3a273))).map Grid.toRows)
private def box27686_6_gram695_run0 : Option (Grid 12) := box27686_6_gram695_run0Rows.map Grid.ofRows
private theorem box27686_6_gram695_run0_eq : (box27686_6_gram691_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62132a061a5a27382732173a62132a061a5a273217382a1a62132a0984061a5a62161a5a621914061a5a67575a380a3a273217332a087a3a27332a0a273a65363525371a341403132a084a743a787a375a3a273527363725371a051a3415041403132a043a775a3a273)) = box27686_6_gram695_run0 := by decide +kernel

private def box27686_6_gram695_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram695_run0.bind (run row27686Orientation.signs 24 0x61a5a62161a5a62132a061a5a27382732173a62132a061a5a273217382a1a62132a0984061a5a62161a5a621914061a5))).map Grid.toRows)
private def box27686_6_gram695_run32 : Option (Grid 12) := box27686_6_gram695_run32Rows.map Grid.ofRows
private theorem box27686_6_gram695_run32_eq : (box27686_6_gram695_run0.bind (run row27686Orientation.signs 24 0x61a5a62161a5a62132a061a5a27382732173a62132a061a5a273217382a1a62132a0984061a5a62161a5a621914061a5)) = box27686_6_gram695_run32 := by decide +kernel

private theorem box27686_6_gram695_run : box27686_6_gram691_right.bind (run row27686Orientation.signs 56 0x61a5a62161a5a62132a061a5a27382732173a62132a061a5a273217382a1a62132a0984061a5a62161a5a621914061a5a67575a380a3a273217332a087a3a27332a0a273a65363525371a341403132a084a743a787a375a3a273527363725371a051a3415041403132a043a775a3a273) = box27686_6_gram695_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x61a5a62161a5a62132a061a5a27382732173a62132a061a5a273217382a1a62132a0984061a5a62161a5a621914061a5a67575a380a3a273217332a087a3a27332a0a273a65363525371a341403132a084a743a787a375a3a273527363725371a051a3415041403132a043a775a3a273 box27686_6_gram695_run0_eq (box27686_6_gram695_run32_eq)

private def box27686_6_gram695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram695_run32 0 0 1 7 (-75657216299185) false).map Grid.toRows)
private def box27686_6_gram695_left : Option (Grid 12) := box27686_6_gram695_leftRows.map Grid.ofRows
private theorem box27686_6_gram695_left_eq : splitChild? row27686Orientation.signs box27686_6_gram695_run32 0 0 1 7 (-75657216299185) false = box27686_6_gram695_left := by decide +kernel

private def box27686_6_gram695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram695_run32 0 0 1 7 (-75657216299185) true).map Grid.toRows)
private def box27686_6_gram695_right : Option (Grid 12) := box27686_6_gram695_rightRows.map Grid.ofRows
private theorem box27686_6_gram695_right_eq : splitChild? row27686Orientation.signs box27686_6_gram695_run32 0 0 1 7 (-75657216299185) true = box27686_6_gram695_right := by decide +kernel

private def box27686_6_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram695_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a3987396715371a341862176219740914086b996b843a761a5a67587a375a382a390a39873a27382732173914396715371a3414031a621862132a0a9409840974043a761a5a67575a384932173a073914376a2a072a471847153714371974197317031a621))).map Grid.toRows)
private def box27686_6_gram696_run0 : Option (Grid 12) := box27686_6_gram696_run0Rows.map Grid.ofRows
private theorem box27686_6_gram696_run0_eq : (box27686_6_gram695_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a3987396715371a341862176219740914086b996b843a761a5a67587a375a382a390a39873a27382732173914396715371a3414031a621862132a0a9409840974043a761a5a67575a384932173a073914376a2a072a471847153714371974197317031a621)) = box27686_6_gram696_run0 := by decide +kernel

private def box27686_6_gram696_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram696_run0.bind (run row27686Orientation.signs 23 0x63b8b39898b6637575a3987396715371a341862176219740914086b996b843a761a5a67587a375a382a390a39873))).map Grid.toRows)
private def box27686_6_gram696_run32 : Option (Grid 12) := box27686_6_gram696_run32Rows.map Grid.ofRows
private theorem box27686_6_gram696_run32_eq : (box27686_6_gram696_run0.bind (run row27686Orientation.signs 23 0x63b8b39898b6637575a3987396715371a341862176219740914086b996b843a761a5a67587a375a382a390a39873)) = box27686_6_gram696_run32 := by decide +kernel

private theorem box27686_6_gram696_run : box27686_6_gram695_left.bind (run row27686Orientation.signs 55 0x63b8b39898b6637575a3987396715371a341862176219740914086b996b843a761a5a67587a375a382a390a39873a27382732173914396715371a3414031a621862132a0a9409840974043a761a5a67575a384932173a073914376a2a072a471847153714371974197317031a621) = box27686_6_gram696_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x63b8b39898b6637575a3987396715371a341862176219740914086b996b843a761a5a67587a375a382a390a39873a27382732173914396715371a3414031a621862132a0a9409840974043a761a5a67575a384932173a073914376a2a072a471847153714371974197317031a621 box27686_6_gram696_run0_eq (box27686_6_gram696_run32_eq)

def box27686_6_gram696 : Tree 12 := .close 55 0x63b8b39898b6637575a3987396715371a341862176219740914086b996b843a761a5a67587a375a382a390a39873a27382732173914396715371a3414031a621862132a0a9409840974043a761a5a67575a384932173a073914376a2a072a471847153714371974197317031a621
private theorem box27686_6_gram696_checked : box27686_6_gram696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram695_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram696_run (by decide +kernel)

private def box27686_6_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram695_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6967563759574975475a39753956296715471537197318621762192a0a94098409740914086b961a575a392a390a380a38493a273827352732173914382a19671a051a341973150314031a62132a0a940984043a761a5a67575a3849321738073914376a2a072a4718471537143717031a621))).map Grid.toRows)
private def box27686_6_gram697_run0 : Option (Grid 12) := box27686_6_gram697_run0Rows.map Grid.ofRows
private theorem box27686_6_gram697_run0_eq : (box27686_6_gram695_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6967563759574975475a39753956296715471537197318621762192a0a94098409740914086b961a575a392a390a380a38493a273827352732173914382a19671a051a341973150314031a62132a0a940984043a761a5a67575a3849321738073914376a2a072a4718471537143717031a621)) = box27686_6_gram697_run0 := by decide +kernel

private def box27686_6_gram697_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram697_run0.bind (run row27686Orientation.signs 28 0x63b8b39898b6967563759574975475a39753956296715471537197318621762192a0a94098409740914086b961a575a392a390a380a38493))).map Grid.toRows)
private def box27686_6_gram697_run32 : Option (Grid 12) := box27686_6_gram697_run32Rows.map Grid.ofRows
private theorem box27686_6_gram697_run32_eq : (box27686_6_gram697_run0.bind (run row27686Orientation.signs 28 0x63b8b39898b6967563759574975475a39753956296715471537197318621762192a0a94098409740914086b961a575a392a390a380a38493)) = box27686_6_gram697_run32 := by decide +kernel

private theorem box27686_6_gram697_run : box27686_6_gram695_right.bind (run row27686Orientation.signs 60 0x63b8b39898b6967563759574975475a39753956296715471537197318621762192a0a94098409740914086b961a575a392a390a380a38493a273827352732173914382a19671a051a341973150314031a62132a0a940984043a761a5a67575a3849321738073914376a2a072a4718471537143717031a621) = box27686_6_gram697_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x63b8b39898b6967563759574975475a39753956296715471537197318621762192a0a94098409740914086b961a575a392a390a380a38493a273827352732173914382a19671a051a341973150314031a62132a0a940984043a761a5a67575a3849321738073914376a2a072a4718471537143717031a621 box27686_6_gram697_run0_eq (box27686_6_gram697_run32_eq)

def box27686_6_gram697 : Tree 12 := .close 60 0x63b8b39898b6967563759574975475a39753956296715471537197318621762192a0a94098409740914086b961a575a392a390a380a38493a273827352732173914382a19671a051a341973150314031a62132a0a940984043a761a5a67575a3849321738073914376a2a072a4718471537143717031a621
private theorem box27686_6_gram697_checked : box27686_6_gram697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram695_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram697_run (by decide +kernel)

def box27686_6_gram695 : Tree 12 := .split 56 0x61a5a62161a5a62132a061a5a27382732173a62132a061a5a273217382a1a62132a0984061a5a62161a5a621914061a5a67575a380a3a273217332a087a3a27332a0a273a65363525371a341403132a084a743a787a375a3a273527363725371a051a3415041403132a043a775a3a273 1 7 (-75657216299185) box27686_6_gram696 box27686_6_gram697
private theorem box27686_6_gram695_checked : box27686_6_gram695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram691_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram695_run box27686_6_gram695_left_eq box27686_6_gram695_right_eq box27686_6_gram696_checked box27686_6_gram697_checked

def box27686_6_gram691 : Tree 12 := .split 12 0x32a0a27332a0a273a341a03132a043a7a27387a1a471a051 3 7 (23933542475792) box27686_6_gram692 box27686_6_gram695
private theorem box27686_6_gram691_checked : box27686_6_gram691.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram690_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram691_run box27686_6_gram691_left_eq box27686_6_gram691_right_eq box27686_6_gram692_checked box27686_6_gram695_checked

private def box27686_6_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram690_right.bind (run row27686Orientation.signs 28 0x43b9b485b375b79497a375a3b7838573a94387a185a173a1a47184715471a3715371437187a375a384a381a371a3a17373a153a1a341a931))).map Grid.toRows)
private def box27686_6_gram698_run0 : Option (Grid 12) := box27686_6_gram698_run0Rows.map Grid.ofRows
private theorem box27686_6_gram698_run0_eq : (box27686_6_gram690_right.bind (run row27686Orientation.signs 28 0x43b9b485b375b79497a375a3b7838573a94387a185a173a1a47184715471a3715371437187a375a384a381a371a3a17373a153a1a341a931)) = box27686_6_gram698_run0 := by decide +kernel

private theorem box27686_6_gram698_run : box27686_6_gram690_right.bind (run row27686Orientation.signs 28 0x43b9b485b375b79497a375a3b7838573a94387a185a173a1a47184715471a3715371437187a375a384a381a371a3a17373a153a1a341a931) = box27686_6_gram698_run0 :=
  box27686_6_gram698_run0_eq

def box27686_6_gram698 : Tree 12 := .close 28 0x43b9b485b375b79497a375a3b7838573a94387a185a173a1a47184715471a3715371437187a375a384a381a371a3a17373a153a1a341a931
private theorem box27686_6_gram698_checked : box27686_6_gram698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram690_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram698_run (by decide +kernel)

def box27686_6_gram690 : Tree 12 := .split 11 0x504192305471a931403143a775a3a173a471a3714371 1 10 (177046310482857) box27686_6_gram691 box27686_6_gram698
private theorem box27686_6_gram690_checked : box27686_6_gram690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram680_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram690_run box27686_6_gram690_left_eq box27686_6_gram690_right_eq box27686_6_gram691_checked box27686_6_gram698_checked

def box27686_6_gram680 : Tree 12 := .split 2 0x437575a3 1 7 (-87423006527693) box27686_6_gram681 box27686_6_gram690
theorem box27686_6_gram680_checked : box27686_6_gram680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram679_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram680_run box27686_6_gram680_left_eq box27686_6_gram680_right_eq box27686_6_gram681_checked box27686_6_gram690_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
