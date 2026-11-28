module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram320_right.bind (run row27686Orientation.signs 7 0x403143714375957475a154a1a471))).map Grid.toRows)
private def box27686_31_gram328_run0 : Option (Grid 12) := box27686_31_gram328_run0Rows.map Grid.ofRows
private theorem box27686_31_gram328_run0_eq : (box27686_31_gram320_right.bind (run row27686Orientation.signs 7 0x403143714375957475a154a1a471)) = box27686_31_gram328_run0 := by decide +kernel

private theorem box27686_31_gram328_run : box27686_31_gram320_right.bind (run row27686Orientation.signs 7 0x403143714375957475a154a1a471) = box27686_31_gram328_run0 :=
  box27686_31_gram328_run0_eq

private def box27686_31_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram328_run0 0 0 3 7 (-36345323343147) false).map Grid.toRows)
private def box27686_31_gram328_left : Option (Grid 12) := box27686_31_gram328_leftRows.map Grid.ofRows
private theorem box27686_31_gram328_left_eq : splitChild? row27686Orientation.signs box27686_31_gram328_run0 0 0 3 7 (-36345323343147) false = box27686_31_gram328_left := by decide +kernel

private def box27686_31_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram328_run0 0 0 3 7 (-36345323343147) true).map Grid.toRows)
private def box27686_31_gram328_right : Option (Grid 12) := box27686_31_gram328_rightRows.map Grid.ofRows
private theorem box27686_31_gram328_right_eq : splitChild? row27686Orientation.signs box27686_31_gram328_run0 0 0 3 7 (-36345323343147) true = box27686_31_gram328_right := by decide +kernel

private def box27686_31_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram328_left.bind (run row27686Orientation.signs 2 0x31744371))).map Grid.toRows)
private def box27686_31_gram329_run0 : Option (Grid 12) := box27686_31_gram329_run0Rows.map Grid.ofRows
private theorem box27686_31_gram329_run0_eq : (box27686_31_gram328_left.bind (run row27686Orientation.signs 2 0x31744371)) = box27686_31_gram329_run0 := by decide +kernel

private theorem box27686_31_gram329_run : box27686_31_gram328_left.bind (run row27686Orientation.signs 2 0x31744371) = box27686_31_gram329_run0 :=
  box27686_31_gram329_run0_eq

def box27686_31_gram329 : Tree 12 := .close 2 0x31744371
private theorem box27686_31_gram329_checked : box27686_31_gram329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram328_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram329_run (by decide +kernel)

private theorem box27686_31_gram330_run : box27686_31_gram328_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram328_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram328_right

private def box27686_31_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram328_right 0 0 1 7 (-86448839603444) false).map Grid.toRows)
private def box27686_31_gram330_left : Option (Grid 12) := box27686_31_gram330_leftRows.map Grid.ofRows
private theorem box27686_31_gram330_left_eq : splitChild? row27686Orientation.signs box27686_31_gram328_right 0 0 1 7 (-86448839603444) false = box27686_31_gram330_left := by decide +kernel

private def box27686_31_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram328_right 0 0 1 7 (-86448839603444) true).map Grid.toRows)
private def box27686_31_gram330_right : Option (Grid 12) := box27686_31_gram330_rightRows.map Grid.ofRows
private theorem box27686_31_gram330_right_eq : splitChild? row27686Orientation.signs box27686_31_gram328_right 0 0 1 7 (-86448839603444) true = box27686_31_gram330_right := by decide +kernel

private def box27686_31_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram330_left.bind (run row27686Orientation.signs 16 0x87939871974091409043974140313270914087a38473a0739143a37143717031))).map Grid.toRows)
private def box27686_31_gram331_run0 : Option (Grid 12) := box27686_31_gram331_run0Rows.map Grid.ofRows
private theorem box27686_31_gram331_run0_eq : (box27686_31_gram330_left.bind (run row27686Orientation.signs 16 0x87939871974091409043974140313270914087a38473a0739143a37143717031)) = box27686_31_gram331_run0 := by decide +kernel

private theorem box27686_31_gram331_run : box27686_31_gram330_left.bind (run row27686Orientation.signs 16 0x87939871974091409043974140313270914087a38473a0739143a37143717031) = box27686_31_gram331_run0 :=
  box27686_31_gram331_run0_eq

private def box27686_31_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram331_run0 0 0 1 10 (108857933793623) false).map Grid.toRows)
private def box27686_31_gram331_left : Option (Grid 12) := box27686_31_gram331_leftRows.map Grid.ofRows
private theorem box27686_31_gram331_left_eq : splitChild? row27686Orientation.signs box27686_31_gram331_run0 0 0 1 10 (108857933793623) false = box27686_31_gram331_left := by decide +kernel

private def box27686_31_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram331_run0 0 0 1 10 (108857933793623) true).map Grid.toRows)
private def box27686_31_gram331_right : Option (Grid 12) := box27686_31_gram331_rightRows.map Grid.ofRows
private theorem box27686_31_gram331_right_eq : splitChild? row27686Orientation.signs box27686_31_gram331_run0 0 0 1 10 (108857933793623) true = box27686_31_gram331_right := by decide +kernel

private def box27686_31_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram331_left.bind (run row27686Orientation.signs 32 0x706576b3b763b7537653b562b3526352b732b39852b6b2659873b573b273b75387a1b7818741b398b198b785b794917497839873b5738573817387a1857187416320b193b7838173605287a184a18741b398b79484939783987352738173507398718471537187a375a1a471a371))).map Grid.toRows)
private def box27686_31_gram332_run0 : Option (Grid 12) := box27686_31_gram332_run0Rows.map Grid.ofRows
private theorem box27686_31_gram332_run0_eq : (box27686_31_gram331_left.bind (run row27686Orientation.signs 32 0x706576b3b763b7537653b562b3526352b732b39852b6b2659873b573b273b75387a1b7818741b398b198b785b794917497839873b5738573817387a1857187416320b193b7838173605287a184a18741b398b79484939783987352738173507398718471537187a375a1a471a371)) = box27686_31_gram332_run0 := by decide +kernel

private def box27686_31_gram332_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram332_run0.bind (run row27686Orientation.signs 23 0x706576b3b763b7537653b562b3526352b732b39852b6b2659873b573b273b75387a1b7818741b398b198b785b794))).map Grid.toRows)
private def box27686_31_gram332_run32 : Option (Grid 12) := box27686_31_gram332_run32Rows.map Grid.ofRows
private theorem box27686_31_gram332_run32_eq : (box27686_31_gram332_run0.bind (run row27686Orientation.signs 23 0x706576b3b763b7537653b562b3526352b732b39852b6b2659873b573b273b75387a1b7818741b398b198b785b794)) = box27686_31_gram332_run32 := by decide +kernel

private theorem box27686_31_gram332_run : box27686_31_gram331_left.bind (run row27686Orientation.signs 55 0x706576b3b763b7537653b562b3526352b732b39852b6b2659873b573b273b75387a1b7818741b398b198b785b794917497839873b5738573817387a1857187416320b193b7838173605287a184a18741b398b79484939783987352738173507398718471537187a375a1a471a371) = box27686_31_gram332_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x706576b3b763b7537653b562b3526352b732b39852b6b2659873b573b273b75387a1b7818741b398b198b785b794917497839873b5738573817387a1857187416320b193b7838173605287a184a18741b398b79484939783987352738173507398718471537187a375a1a471a371 box27686_31_gram332_run0_eq (box27686_31_gram332_run32_eq)

def box27686_31_gram332 : Tree 12 := .close 55 0x706576b3b763b7537653b562b3526352b732b39852b6b2659873b573b273b75387a1b7818741b398b198b785b794917497839873b5738573817387a1857187416320b193b7838173605287a184a18741b398b79484939783987352738173507398718471537187a375a1a471a371
private theorem box27686_31_gram332_checked : box27686_31_gram332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram331_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram332_run (by decide +kernel)

private def box27686_31_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram331_right.bind (run row27686Orientation.signs 17 0x60525041a940a98352735073987154715371a04164a5a67587a375a154a1a471a371))).map Grid.toRows)
private def box27686_31_gram333_run0 : Option (Grid 12) := box27686_31_gram333_run0Rows.map Grid.ofRows
private theorem box27686_31_gram333_run0_eq : (box27686_31_gram331_right.bind (run row27686Orientation.signs 17 0x60525041a940a98352735073987154715371a04164a5a67587a375a154a1a471a371)) = box27686_31_gram333_run0 := by decide +kernel

private theorem box27686_31_gram333_run : box27686_31_gram331_right.bind (run row27686Orientation.signs 17 0x60525041a940a98352735073987154715371a04164a5a67587a375a154a1a471a371) = box27686_31_gram333_run0 :=
  box27686_31_gram333_run0_eq

private def box27686_31_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram333_run0 0 0 3 7 (-30487128557609) false).map Grid.toRows)
private def box27686_31_gram333_left : Option (Grid 12) := box27686_31_gram333_leftRows.map Grid.ofRows
private theorem box27686_31_gram333_left_eq : splitChild? row27686Orientation.signs box27686_31_gram333_run0 0 0 3 7 (-30487128557609) false = box27686_31_gram333_left := by decide +kernel

private def box27686_31_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram333_run0 0 0 3 7 (-30487128557609) true).map Grid.toRows)
private def box27686_31_gram333_right : Option (Grid 12) := box27686_31_gram333_rightRows.map Grid.ofRows
private theorem box27686_31_gram333_right_eq : splitChild? row27686Orientation.signs box27686_31_gram333_run0 0 0 3 7 (-30487128557609) true = box27686_31_gram333_right := by decide +kernel

private def box27686_31_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram333_left.bind (run row27686Orientation.signs 32 0xb3a8ba9898b686b5b375ba7396738673b573b7637653b3527632b78163b9b375b175b26596a3b793b573b792b35296a18571a675b265b5737632b781b398b19861a592a38793b1939873857391738173a6536352a940974063b8b398b794b184879384939873a2735273a04197314031327097409140632087a390a3a9839873a371537143717031))).map Grid.toRows)
private def box27686_31_gram334_run0 : Option (Grid 12) := box27686_31_gram334_run0Rows.map Grid.ofRows
private theorem box27686_31_gram334_run0_eq : (box27686_31_gram333_left.bind (run row27686Orientation.signs 32 0xb3a8ba9898b686b5b375ba7396738673b573b7637653b3527632b78163b9b375b175b26596a3b793b573b792b35296a18571a675b265b5737632b781b398b19861a592a38793b1939873857391738173a6536352a940974063b8b398b794b184879384939873a2735273a04197314031327097409140632087a390a3a9839873a371537143717031)) = box27686_31_gram334_run0 := by decide +kernel

private def box27686_31_gram334_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram334_run0.bind (run row27686Orientation.signs 32 0xb3a8ba9898b686b5b375ba7396738673b573b7637653b3527632b78163b9b375b175b26596a3b793b573b792b35296a18571a675b265b5737632b781b398b19861a592a38793b193))).map Grid.toRows)
private def box27686_31_gram334_run32 : Option (Grid 12) := box27686_31_gram334_run32Rows.map Grid.ofRows
private theorem box27686_31_gram334_run32_eq : (box27686_31_gram334_run0.bind (run row27686Orientation.signs 32 0xb3a8ba9898b686b5b375ba7396738673b573b7637653b3527632b78163b9b375b175b26596a3b793b573b792b35296a18571a675b265b5737632b781b398b19861a592a38793b193)) = box27686_31_gram334_run32 := by decide +kernel

private def box27686_31_gram334_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram334_run32.bind (run row27686Orientation.signs 4 0xb3a8ba9898b686b5))).map Grid.toRows)
private def box27686_31_gram334_run64 : Option (Grid 12) := box27686_31_gram334_run64Rows.map Grid.ofRows
private theorem box27686_31_gram334_run64_eq : (box27686_31_gram334_run32.bind (run row27686Orientation.signs 4 0xb3a8ba9898b686b5)) = box27686_31_gram334_run64 := by decide +kernel

private theorem box27686_31_gram334_run : box27686_31_gram333_left.bind (run row27686Orientation.signs 68 0xb3a8ba9898b686b5b375ba7396738673b573b7637653b3527632b78163b9b375b175b26596a3b793b573b792b35296a18571a675b265b5737632b781b398b19861a592a38793b1939873857391738173a6536352a940974063b8b398b794b184879384939873a2735273a04197314031327097409140632087a390a3a9839873a371537143717031) = box27686_31_gram334_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0xb3a8ba9898b686b5b375ba7396738673b573b7637653b3527632b78163b9b375b175b26596a3b793b573b792b35296a18571a675b265b5737632b781b398b19861a592a38793b1939873857391738173a6536352a940974063b8b398b794b184879384939873a2735273a04197314031327097409140632087a390a3a9839873a371537143717031 box27686_31_gram334_run0_eq (run_from_eq row27686Orientation.signs 32 4 0xb3a8ba9898b686b5b375ba7396738673b573b7637653b3527632b78163b9b375b175b26596a3b793b573b792b35296a18571a675b265b5737632b781b398b19861a592a38793b193 box27686_31_gram334_run32_eq (box27686_31_gram334_run64_eq))

def box27686_31_gram334 : Tree 12 := .close 68 0xb3a8ba9898b686b5b375ba7396738673b573b7637653b3527632b78163b9b375b175b26596a3b793b573b792b35296a18571a675b265b5737632b781b398b19861a592a38793b1939873857391738173a6536352a940974063b8b398b794b184879384939873a2735273a04197314031327097409140632087a390a3a9839873a371537143717031
private theorem box27686_31_gram334_checked : box27686_31_gram334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram333_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram334_run (by decide +kernel)

private def box27686_31_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram333_right.bind (run row27686Orientation.signs 32 0x96739763965376539643649295626352763263b996b852b6b284b573b792b3528621b4909650645086b996b8b0a895b6b265b06596a3b573817396a1ba81b781b48184718741862186b963b996b8b19861a5a675b184b193957382738173a65363526052763296a1847187418621b39842a761a5b79492a397839873a273827352739173817321738073a653635284713270a9409740632087a390a387938493a98398735273a0735073a37170313270))).map Grid.toRows)
private def box27686_31_gram335_run0 : Option (Grid 12) := box27686_31_gram335_run0Rows.map Grid.ofRows
private theorem box27686_31_gram335_run0_eq : (box27686_31_gram333_right.bind (run row27686Orientation.signs 32 0x96739763965376539643649295626352763263b996b852b6b284b573b792b3528621b4909650645086b996b8b0a895b6b265b06596a3b573817396a1ba81b781b48184718741862186b963b996b8b19861a5a675b184b193957382738173a65363526052763296a1847187418621b39842a761a5b79492a397839873a273827352739173817321738073a653635284713270a9409740632087a390a387938493a98398735273a0735073a37170313270)) = box27686_31_gram335_run0 := by decide +kernel

private def box27686_31_gram335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram335_run0.bind (run row27686Orientation.signs 32 0x96739763965376539643649295626352763263b996b852b6b284b573b792b3528621b4909650645086b996b8b0a895b6b265b06596a3b573817396a1ba81b781b48184718741862186b963b996b8b19861a5a675b184b193957382738173a65363526052763296a1847187418621b398))).map Grid.toRows)
private def box27686_31_gram335_run32 : Option (Grid 12) := box27686_31_gram335_run32Rows.map Grid.ofRows
private theorem box27686_31_gram335_run32_eq : (box27686_31_gram335_run0.bind (run row27686Orientation.signs 32 0x96739763965376539643649295626352763263b996b852b6b284b573b792b3528621b4909650645086b996b8b0a895b6b265b06596a3b573817396a1ba81b781b48184718741862186b963b996b8b19861a5a675b184b193957382738173a65363526052763296a1847187418621b398)) = box27686_31_gram335_run32 := by decide +kernel

private def box27686_31_gram335_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram335_run32.bind (run row27686Orientation.signs 24 0x96739763965376539643649295626352763263b996b852b6b284b573b792b3528621b4909650645086b996b8b0a895b6))).map Grid.toRows)
private def box27686_31_gram335_run64 : Option (Grid 12) := box27686_31_gram335_run64Rows.map Grid.ofRows
private theorem box27686_31_gram335_run64_eq : (box27686_31_gram335_run32.bind (run row27686Orientation.signs 24 0x96739763965376539643649295626352763263b996b852b6b284b573b792b3528621b4909650645086b996b8b0a895b6)) = box27686_31_gram335_run64 := by decide +kernel

private theorem box27686_31_gram335_run : box27686_31_gram333_right.bind (run row27686Orientation.signs 88 0x96739763965376539643649295626352763263b996b852b6b284b573b792b3528621b4909650645086b996b8b0a895b6b265b06596a3b573817396a1ba81b781b48184718741862186b963b996b8b19861a5a675b184b193957382738173a65363526052763296a1847187418621b39842a761a5b79492a397839873a273827352739173817321738073a653635284713270a9409740632087a390a387938493a98398735273a0735073a37170313270) = box27686_31_gram335_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0x96739763965376539643649295626352763263b996b852b6b284b573b792b3528621b4909650645086b996b8b0a895b6b265b06596a3b573817396a1ba81b781b48184718741862186b963b996b8b19861a5a675b184b193957382738173a65363526052763296a1847187418621b39842a761a5b79492a397839873a273827352739173817321738073a653635284713270a9409740632087a390a387938493a98398735273a0735073a37170313270 box27686_31_gram335_run0_eq (run_from_eq row27686Orientation.signs 32 24 0x96739763965376539643649295626352763263b996b852b6b284b573b792b3528621b4909650645086b996b8b0a895b6b265b06596a3b573817396a1ba81b781b48184718741862186b963b996b8b19861a5a675b184b193957382738173a65363526052763296a1847187418621b398 box27686_31_gram335_run32_eq (box27686_31_gram335_run64_eq))

def box27686_31_gram335 : Tree 12 := .close 88 0x96739763965376539643649295626352763263b996b852b6b284b573b792b3528621b4909650645086b996b8b0a895b6b265b06596a3b573817396a1ba81b781b48184718741862186b963b996b8b19861a5a675b184b193957382738173a65363526052763296a1847187418621b39842a761a5b79492a397839873a273827352739173817321738073a653635284713270a9409740632087a390a387938493a98398735273a0735073a37170313270
private theorem box27686_31_gram335_checked : box27686_31_gram335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram333_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram335_run (by decide +kernel)

def box27686_31_gram333 : Tree 12 := .split 17 0x60525041a940a98352735073987154715371a04164a5a67587a375a154a1a471a371 3 7 (-30487128557609) box27686_31_gram334 box27686_31_gram335
private theorem box27686_31_gram333_checked : box27686_31_gram333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram331_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram333_run box27686_31_gram333_left_eq box27686_31_gram333_right_eq box27686_31_gram334_checked box27686_31_gram335_checked

def box27686_31_gram331 : Tree 12 := .split 16 0x87939871974091409043974140313270914087a38473a0739143a37143717031 1 10 (108857933793623) box27686_31_gram332 box27686_31_gram333
private theorem box27686_31_gram331_checked : box27686_31_gram331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram330_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram331_run box27686_31_gram331_left_eq box27686_31_gram331_right_eq box27686_31_gram332_checked box27686_31_gram333_checked

private def box27686_31_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram330_right.bind (run row27686Orientation.signs 23 0x52732173213032102130321084932173507384715371983184314031327087a375a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_31_gram336_run0 : Option (Grid 12) := box27686_31_gram336_run0Rows.map Grid.ofRows
private theorem box27686_31_gram336_run0_eq : (box27686_31_gram330_right.bind (run row27686Orientation.signs 23 0x52732173213032102130321084932173507384715371983184314031327087a375a3914375a1a471a37143717031)) = box27686_31_gram336_run0 := by decide +kernel

private theorem box27686_31_gram336_run : box27686_31_gram330_right.bind (run row27686Orientation.signs 23 0x52732173213032102130321084932173507384715371983184314031327087a375a3914375a1a471a37143717031) = box27686_31_gram336_run0 :=
  box27686_31_gram336_run0_eq

private def box27686_31_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram336_run0 0 0 1 10 (108857933793623) false).map Grid.toRows)
private def box27686_31_gram336_left : Option (Grid 12) := box27686_31_gram336_leftRows.map Grid.ofRows
private theorem box27686_31_gram336_left_eq : splitChild? row27686Orientation.signs box27686_31_gram336_run0 0 0 1 10 (108857933793623) false = box27686_31_gram336_left := by decide +kernel

private def box27686_31_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram336_run0 0 0 1 10 (108857933793623) true).map Grid.toRows)
private def box27686_31_gram336_right : Option (Grid 12) := box27686_31_gram336_rightRows.map Grid.ofRows
private theorem box27686_31_gram336_right_eq : splitChild? row27686Orientation.signs box27686_31_gram336_run0 0 0 1 10 (108857933793623) true = box27686_31_gram336_right := by decide +kernel

private def box27686_31_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram336_left.bind (run row27686Orientation.signs 32 0x6352605287412130321052738173217384a18741213032108173217387412130321096a184a12130321061a5a67581732173a653635287415041a940213032108493a9835273817321735073954354715371a041984021306320321087a380a32173a0738073605275a184a1a471a371a04121303210))).map Grid.toRows)
private def box27686_31_gram337_run0 : Option (Grid 12) := box27686_31_gram337_run0Rows.map Grid.ofRows
private theorem box27686_31_gram337_run0_eq : (box27686_31_gram336_left.bind (run row27686Orientation.signs 32 0x6352605287412130321052738173217384a18741213032108173217387412130321096a184a12130321061a5a67581732173a653635287415041a940213032108493a9835273817321735073954354715371a041984021306320321087a380a32173a0738073605275a184a1a471a371a04121303210)) = box27686_31_gram337_run0 := by decide +kernel

private def box27686_31_gram337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram337_run0.bind (run row27686Orientation.signs 27 0x6352605287412130321052738173217384a18741213032108173217387412130321096a184a12130321061a5a67581732173a6536352))).map Grid.toRows)
private def box27686_31_gram337_run32 : Option (Grid 12) := box27686_31_gram337_run32Rows.map Grid.ofRows
private theorem box27686_31_gram337_run32_eq : (box27686_31_gram337_run0.bind (run row27686Orientation.signs 27 0x6352605287412130321052738173217384a18741213032108173217387412130321096a184a12130321061a5a67581732173a6536352)) = box27686_31_gram337_run32 := by decide +kernel

private theorem box27686_31_gram337_run : box27686_31_gram336_left.bind (run row27686Orientation.signs 59 0x6352605287412130321052738173217384a18741213032108173217387412130321096a184a12130321061a5a67581732173a653635287415041a940213032108493a9835273817321735073954354715371a041984021306320321087a380a32173a0738073605275a184a1a471a371a04121303210) = box27686_31_gram337_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x6352605287412130321052738173217384a18741213032108173217387412130321096a184a12130321061a5a67581732173a653635287415041a940213032108493a9835273817321735073954354715371a041984021306320321087a380a32173a0738073605275a184a1a471a371a04121303210 box27686_31_gram337_run0_eq (box27686_31_gram337_run32_eq)

private def box27686_31_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram337_run32 0 0 3 7 (-30487128557609) false).map Grid.toRows)
private def box27686_31_gram337_left : Option (Grid 12) := box27686_31_gram337_leftRows.map Grid.ofRows
private theorem box27686_31_gram337_left_eq : splitChild? row27686Orientation.signs box27686_31_gram337_run32 0 0 3 7 (-30487128557609) false = box27686_31_gram337_left := by decide +kernel

private def box27686_31_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram337_run32 0 0 3 7 (-30487128557609) true).map Grid.toRows)
private def box27686_31_gram337_right : Option (Grid 12) := box27686_31_gram337_rightRows.map Grid.ofRows
private theorem box27686_31_gram337_right_eq : splitChild? row27686Orientation.signs box27686_31_gram337_run32 0 0 3 7 (-30487128557609) true = box27686_31_gram337_right := by decide +kernel

private def box27686_31_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram337_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a685968398738573a653635287a18571974187418621a94091402130321086b996b861a59083987382735273817321738073a65363528471537197418741a041804140318621965091402130321061a587a395a375a382a390a38493a983a2738273527381732173a0735073a65395439143607263527632a371537143717031))).map Grid.toRows)
private def box27686_31_gram338_run0 : Option (Grid 12) := box27686_31_gram338_run0Rows.map Grid.ofRows
private theorem box27686_31_gram338_run0_eq : (box27686_31_gram337_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a685968398738573a653635287a18571974187418621a94091402130321086b996b861a59083987382735273817321738073a65363528471537197418741a041804140318621965091402130321061a587a395a375a382a390a38493a983a2738273527381732173a0735073a65395439143607263527632a371537143717031)) = box27686_31_gram338_run0 := by decide +kernel

private def box27686_31_gram338_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram338_run0.bind (run row27686Orientation.signs 32 0x63a996b898b6a685968398738573a653635287a18571974187418621a94091402130321086b996b861a59083987382735273817321738073a65363528471537197418741a041))).map Grid.toRows)
private def box27686_31_gram338_run32 : Option (Grid 12) := box27686_31_gram338_run32Rows.map Grid.ofRows
private theorem box27686_31_gram338_run32_eq : (box27686_31_gram338_run0.bind (run row27686Orientation.signs 32 0x63a996b898b6a685968398738573a653635287a18571974187418621a94091402130321086b996b861a59083987382735273817321738073a65363528471537197418741a041)) = box27686_31_gram338_run32 := by decide +kernel

private def box27686_31_gram338_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram338_run32.bind (run row27686Orientation.signs 3 0x63a996b898b6))).map Grid.toRows)
private def box27686_31_gram338_run64 : Option (Grid 12) := box27686_31_gram338_run64Rows.map Grid.ofRows
private theorem box27686_31_gram338_run64_eq : (box27686_31_gram338_run32.bind (run row27686Orientation.signs 3 0x63a996b898b6)) = box27686_31_gram338_run64 := by decide +kernel

private theorem box27686_31_gram338_run : box27686_31_gram337_left.bind (run row27686Orientation.signs 67 0x63a996b898b6a685968398738573a653635287a18571974187418621a94091402130321086b996b861a59083987382735273817321738073a65363528471537197418741a041804140318621965091402130321061a587a395a375a382a390a38493a983a2738273527381732173a0735073a65395439143607263527632a371537143717031) = box27686_31_gram338_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x63a996b898b6a685968398738573a653635287a18571974187418621a94091402130321086b996b861a59083987382735273817321738073a65363528471537197418741a041804140318621965091402130321061a587a395a375a382a390a38493a983a2738273527381732173a0735073a65395439143607263527632a371537143717031 box27686_31_gram338_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x63a996b898b6a685968398738573a653635287a18571974187418621a94091402130321086b996b861a59083987382735273817321738073a65363528471537197418741a041 box27686_31_gram338_run32_eq (box27686_31_gram338_run64_eq))

def box27686_31_gram338 : Tree 12 := .close 67 0x63a996b898b6a685968398738573a653635287a18571974187418621a94091402130321086b996b861a59083987382735273817321738073a65363528471537197418741a041804140318621965091402130321061a587a395a375a382a390a38493a983a2738273527381732173a0735073a65395439143607263527632a371537143717031
private theorem box27686_31_gram338_checked : box27686_31_gram338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram337_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram338_run (by decide +kernel)

private def box27686_31_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram337_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a68598a3968398738573635287a185a18621965086b996b895749783987382735273817360529741874186219650a94091402130321061a587a395a382a390a3a983a2738273527381732173a0735073a653a3717031))).map Grid.toRows)
private def box27686_31_gram339_run0 : Option (Grid 12) := box27686_31_gram339_run0Rows.map Grid.ofRows
private theorem box27686_31_gram339_run0_eq : (box27686_31_gram337_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a68598a3968398738573635287a185a18621965086b996b895749783987382735273817360529741874186219650a94091402130321061a587a395a382a390a3a983a2738273527381732173a0735073a653a3717031)) = box27686_31_gram339_run0 := by decide +kernel

private def box27686_31_gram339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram339_run0.bind (run row27686Orientation.signs 14 0x63a996b898b6a68598a3968398738573635287a185a18621965086b9))).map Grid.toRows)
private def box27686_31_gram339_run32 : Option (Grid 12) := box27686_31_gram339_run32Rows.map Grid.ofRows
private theorem box27686_31_gram339_run32_eq : (box27686_31_gram339_run0.bind (run row27686Orientation.signs 14 0x63a996b898b6a68598a3968398738573635287a185a18621965086b9)) = box27686_31_gram339_run32 := by decide +kernel

private theorem box27686_31_gram339_run : box27686_31_gram337_right.bind (run row27686Orientation.signs 46 0x63a996b898b6a68598a3968398738573635287a185a18621965086b996b895749783987382735273817360529741874186219650a94091402130321061a587a395a382a390a3a983a2738273527381732173a0735073a653a3717031) = box27686_31_gram339_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x63a996b898b6a68598a3968398738573635287a185a18621965086b996b895749783987382735273817360529741874186219650a94091402130321061a587a395a382a390a3a983a2738273527381732173a0735073a653a3717031 box27686_31_gram339_run0_eq (box27686_31_gram339_run32_eq)

def box27686_31_gram339 : Tree 12 := .close 46 0x63a996b898b6a68598a3968398738573635287a185a18621965086b996b895749783987382735273817360529741874186219650a94091402130321061a587a395a382a390a3a983a2738273527381732173a0735073a653a3717031
private theorem box27686_31_gram339_checked : box27686_31_gram339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram337_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram339_run (by decide +kernel)

def box27686_31_gram337 : Tree 12 := .split 59 0x6352605287412130321052738173217384a18741213032108173217387412130321096a184a12130321061a5a67581732173a653635287415041a940213032108493a9835273817321735073954354715371a041984021306320321087a380a32173a0738073605275a184a1a471a371a04121303210 3 7 (-30487128557609) box27686_31_gram338 box27686_31_gram339
private theorem box27686_31_gram337_checked : box27686_31_gram337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram336_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram337_run box27686_31_gram337_left_eq box27686_31_gram337_right_eq box27686_31_gram338_checked box27686_31_gram339_checked

private def box27686_31_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram336_right.bind (run row27686Orientation.signs 14 0x98408471a041632087a380a352738073605275a1a471a371a0413210))).map Grid.toRows)
private def box27686_31_gram340_run0 : Option (Grid 12) := box27686_31_gram340_run0Rows.map Grid.ofRows
private theorem box27686_31_gram340_run0_eq : (box27686_31_gram336_right.bind (run row27686Orientation.signs 14 0x98408471a041632087a380a352738073605275a1a471a371a0413210)) = box27686_31_gram340_run0 := by decide +kernel

private theorem box27686_31_gram340_run : box27686_31_gram336_right.bind (run row27686Orientation.signs 14 0x98408471a041632087a380a352738073605275a1a471a371a0413210) = box27686_31_gram340_run0 :=
  box27686_31_gram340_run0_eq

private def box27686_31_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram340_run0 0 0 3 7 (-30487128557609) false).map Grid.toRows)
private def box27686_31_gram340_left : Option (Grid 12) := box27686_31_gram340_leftRows.map Grid.ofRows
private theorem box27686_31_gram340_left_eq : splitChild? row27686Orientation.signs box27686_31_gram340_run0 0 0 3 7 (-30487128557609) false = box27686_31_gram340_left := by decide +kernel

private def box27686_31_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram340_run0 0 0 3 7 (-30487128557609) true).map Grid.toRows)
private def box27686_31_gram340_right : Option (Grid 12) := box27686_31_gram340_rightRows.map Grid.ofRows
private theorem box27686_31_gram340_right_eq : splitChild? row27686Orientation.signs box27686_31_gram340_run0 0 0 3 7 (-30487128557609) true = box27686_31_gram340_right := by decide +kernel

private def box27686_31_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram340_left.bind (run row27686Orientation.signs 32 0x5273217321303210a675217376322130321063525273217396a14031a94091402130321061a5a67587a375a3a9832173a073a653914390436352a37153714371))).map Grid.toRows)
private def box27686_31_gram341_run0 : Option (Grid 12) := box27686_31_gram341_run0Rows.map Grid.ofRows
private theorem box27686_31_gram341_run0_eq : (box27686_31_gram340_left.bind (run row27686Orientation.signs 32 0x5273217321303210a675217376322130321063525273217396a14031a94091402130321061a5a67587a375a3a9832173a073a653914390436352a37153714371)) = box27686_31_gram341_run0 := by decide +kernel

private theorem box27686_31_gram341_run : box27686_31_gram340_left.bind (run row27686Orientation.signs 32 0x5273217321303210a675217376322130321063525273217396a14031a94091402130321061a5a67587a375a3a9832173a073a653914390436352a37153714371) = box27686_31_gram341_run0 :=
  box27686_31_gram341_run0_eq

private def box27686_31_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram341_run0 0 0 1 7 (-80846566055899) false).map Grid.toRows)
private def box27686_31_gram341_left : Option (Grid 12) := box27686_31_gram341_leftRows.map Grid.ofRows
private theorem box27686_31_gram341_left_eq : splitChild? row27686Orientation.signs box27686_31_gram341_run0 0 0 1 7 (-80846566055899) false = box27686_31_gram341_left := by decide +kernel

private def box27686_31_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram341_run0 0 0 1 7 (-80846566055899) true).map Grid.toRows)
private def box27686_31_gram341_right : Option (Grid 12) := box27686_31_gram341_rightRows.map Grid.ofRows
private theorem box27686_31_gram341_right_eq : splitChild? row27686Orientation.signs box27686_31_gram341_run0 0 0 1 7 (-80846566055899) true = box27686_31_gram341_right := by decide +kernel

private def box27686_31_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram341_left.bind (run row27686Orientation.signs 32 0x98b686a585a3987396738573a653769263529740321086b9529696a587a396a392a3a9839873a27352739853a6539543635285715471a37153714371974197317031))).map Grid.toRows)
private def box27686_31_gram342_run0 : Option (Grid 12) := box27686_31_gram342_run0Rows.map Grid.ofRows
private theorem box27686_31_gram342_run0_eq : (box27686_31_gram341_left.bind (run row27686Orientation.signs 32 0x98b686a585a3987396738573a653769263529740321086b9529696a587a396a392a3a9839873a27352739853a6539543635285715471a37153714371974197317031)) = box27686_31_gram342_run0 := by decide +kernel

private def box27686_31_gram342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram342_run0.bind (run row27686Orientation.signs 1 0x98b6))).map Grid.toRows)
private def box27686_31_gram342_run32 : Option (Grid 12) := box27686_31_gram342_run32Rows.map Grid.ofRows
private theorem box27686_31_gram342_run32_eq : (box27686_31_gram342_run0.bind (run row27686Orientation.signs 1 0x98b6)) = box27686_31_gram342_run32 := by decide +kernel

private theorem box27686_31_gram342_run : box27686_31_gram341_left.bind (run row27686Orientation.signs 33 0x98b686a585a3987396738573a653769263529740321086b9529696a587a396a392a3a9839873a27352739853a6539543635285715471a37153714371974197317031) = box27686_31_gram342_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x98b686a585a3987396738573a653769263529740321086b9529696a587a396a392a3a9839873a27352739853a6539543635285715471a37153714371974197317031 box27686_31_gram342_run0_eq (box27686_31_gram342_run32_eq)

def box27686_31_gram342 : Tree 12 := .close 33 0x98b686a585a3987396738573a653769263529740321086b9529696a587a396a392a3a9839873a27352739853a6539543635285715471a37153714371974197317031
private theorem box27686_31_gram342_checked : box27686_31_gram342.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram341_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram342_run (by decide +kernel)

private def box27686_31_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram341_right.bind (run row27686Orientation.signs 32 0x816261528132826161902130321086b996b8529686a561a592a382a398738573a2738273527381732173a65395436072965263526052547153719650a94097402130321086b996a5957487a396a375a392a3a9839873a27352732173a07350739853a65376539543914390436072635287a175a185715471a371537143719741973170313210))).map Grid.toRows)
private def box27686_31_gram343_run0 : Option (Grid 12) := box27686_31_gram343_run0Rows.map Grid.ofRows
private theorem box27686_31_gram343_run0_eq : (box27686_31_gram341_right.bind (run row27686Orientation.signs 32 0x816261528132826161902130321086b996b8529686a561a592a382a398738573a2738273527381732173a65395436072965263526052547153719650a94097402130321086b996a5957487a396a375a392a3a9839873a27352732173a07350739853a65376539543914390436072635287a175a185715471a371537143719741973170313210)) = box27686_31_gram343_run0 := by decide +kernel

private def box27686_31_gram343_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram343_run0.bind (run row27686Orientation.signs 32 0x816261528132826161902130321086b996b8529686a561a592a382a398738573a2738273527381732173a65395436072965263526052547153719650a94097402130321086b9))).map Grid.toRows)
private def box27686_31_gram343_run32 : Option (Grid 12) := box27686_31_gram343_run32Rows.map Grid.ofRows
private theorem box27686_31_gram343_run32_eq : (box27686_31_gram343_run0.bind (run row27686Orientation.signs 32 0x816261528132826161902130321086b996b8529686a561a592a382a398738573a2738273527381732173a65395436072965263526052547153719650a94097402130321086b9)) = box27686_31_gram343_run32 := by decide +kernel

private def box27686_31_gram343_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram343_run32.bind (run row27686Orientation.signs 3 0x816261528132))).map Grid.toRows)
private def box27686_31_gram343_run64 : Option (Grid 12) := box27686_31_gram343_run64Rows.map Grid.ofRows
private theorem box27686_31_gram343_run64_eq : (box27686_31_gram343_run32.bind (run row27686Orientation.signs 3 0x816261528132)) = box27686_31_gram343_run64 := by decide +kernel

private theorem box27686_31_gram343_run : box27686_31_gram341_right.bind (run row27686Orientation.signs 67 0x816261528132826161902130321086b996b8529686a561a592a382a398738573a2738273527381732173a65395436072965263526052547153719650a94097402130321086b996a5957487a396a375a392a3a9839873a27352732173a07350739853a65376539543914390436072635287a175a185715471a371537143719741973170313210) = box27686_31_gram343_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x816261528132826161902130321086b996b8529686a561a592a382a398738573a2738273527381732173a65395436072965263526052547153719650a94097402130321086b996a5957487a396a375a392a3a9839873a27352732173a07350739853a65376539543914390436072635287a175a185715471a371537143719741973170313210 box27686_31_gram343_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x816261528132826161902130321086b996b8529686a561a592a382a398738573a2738273527381732173a65395436072965263526052547153719650a94097402130321086b9 box27686_31_gram343_run32_eq (box27686_31_gram343_run64_eq))

def box27686_31_gram343 : Tree 12 := .close 67 0x816261528132826161902130321086b996b8529686a561a592a382a398738573a2738273527381732173a65395436072965263526052547153719650a94097402130321086b996a5957487a396a375a392a3a9839873a27352732173a07350739853a65376539543914390436072635287a175a185715471a371537143719741973170313210
private theorem box27686_31_gram343_checked : box27686_31_gram343.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram341_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram343_run (by decide +kernel)

def box27686_31_gram341 : Tree 12 := .split 32 0x5273217321303210a675217376322130321063525273217396a14031a94091402130321061a5a67587a375a3a9832173a073a653914390436352a37153714371 1 7 (-80846566055899) box27686_31_gram342 box27686_31_gram343
private theorem box27686_31_gram341_checked : box27686_31_gram341.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram340_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram341_run box27686_31_gram341_left_eq box27686_31_gram341_right_eq box27686_31_gram342_checked box27686_31_gram343_checked

private def box27686_31_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram340_right.bind (run row27686Orientation.signs 32 0x21303210a675527381732173763287a191402130321090a3a983217396a198402130321061a5a67521738073a653635284715371a9402130321087a375a3a9832173a073a3717031))).map Grid.toRows)
private def box27686_31_gram344_run0 : Option (Grid 12) := box27686_31_gram344_run0Rows.map Grid.ofRows
private theorem box27686_31_gram344_run0_eq : (box27686_31_gram340_right.bind (run row27686Orientation.signs 32 0x21303210a675527381732173763287a191402130321090a3a983217396a198402130321061a5a67521738073a653635284715371a9402130321087a375a3a9832173a073a3717031)) = box27686_31_gram344_run0 := by decide +kernel

private def box27686_31_gram344_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram344_run0.bind (run row27686Orientation.signs 4 0x21303210a6755273))).map Grid.toRows)
private def box27686_31_gram344_run32 : Option (Grid 12) := box27686_31_gram344_run32Rows.map Grid.ofRows
private theorem box27686_31_gram344_run32_eq : (box27686_31_gram344_run0.bind (run row27686Orientation.signs 4 0x21303210a6755273)) = box27686_31_gram344_run32 := by decide +kernel

private theorem box27686_31_gram344_run : box27686_31_gram340_right.bind (run row27686Orientation.signs 36 0x21303210a675527381732173763287a191402130321090a3a983217396a198402130321061a5a67521738073a653635284715371a9402130321087a375a3a9832173a073a3717031) = box27686_31_gram344_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x21303210a675527381732173763287a191402130321090a3a983217396a198402130321061a5a67521738073a653635284715371a9402130321087a375a3a9832173a073a3717031 box27686_31_gram344_run0_eq (box27686_31_gram344_run32_eq)

private def box27686_31_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram344_run32 0 0 1 7 (-80846566055899) false).map Grid.toRows)
private def box27686_31_gram344_left : Option (Grid 12) := box27686_31_gram344_leftRows.map Grid.ofRows
private theorem box27686_31_gram344_left_eq : splitChild? row27686Orientation.signs box27686_31_gram344_run32 0 0 1 7 (-80846566055899) false = box27686_31_gram344_left := by decide +kernel

private def box27686_31_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram344_run32 0 0 1 7 (-80846566055899) true).map Grid.toRows)
private def box27686_31_gram344_right : Option (Grid 12) := box27686_31_gram344_rightRows.map Grid.ofRows
private theorem box27686_31_gram344_right_eq : splitChild? row27686Orientation.signs box27686_31_gram344_run32 0 0 1 7 (-80846566055899) true = box27686_31_gram344_right := by decide +kernel

private def box27686_31_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram344_left.bind (run row27686Orientation.signs 26 0x98b6968398738621974086b996a561a587a396a395a382a3a9839873a2738273a653954363525471a37163715371437197417031))).map Grid.toRows)
private def box27686_31_gram345_run0 : Option (Grid 12) := box27686_31_gram345_run0Rows.map Grid.ofRows
private theorem box27686_31_gram345_run0_eq : (box27686_31_gram344_left.bind (run row27686Orientation.signs 26 0x98b6968398738621974086b996a561a587a396a395a382a3a9839873a2738273a653954363525471a37163715371437197417031)) = box27686_31_gram345_run0 := by decide +kernel

private theorem box27686_31_gram345_run : box27686_31_gram344_left.bind (run row27686Orientation.signs 26 0x98b6968398738621974086b996a561a587a396a395a382a3a9839873a2738273a653954363525471a37163715371437197417031) = box27686_31_gram345_run0 :=
  box27686_31_gram345_run0_eq

def box27686_31_gram345 : Tree 12 := .close 26 0x98b6968398738621974086b996a561a587a396a395a382a3a9839873a2738273a653954363525471a37163715371437197417031
private theorem box27686_31_gram345_checked : box27686_31_gram345.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram344_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram345_run (by decide +kernel)

private def box27686_31_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram344_right.bind (run row27686Orientation.signs 32 0x63b8b39898b69683987363525371973186212130321086b996a561a5957487a396a375a382a3a9839873a2738273527381732173a65395439143635287a175a15471a3716371537143719741973121303210))).map Grid.toRows)
private def box27686_31_gram346_run0 : Option (Grid 12) := box27686_31_gram346_run0Rows.map Grid.ofRows
private theorem box27686_31_gram346_run0_eq : (box27686_31_gram344_right.bind (run row27686Orientation.signs 32 0x63b8b39898b69683987363525371973186212130321086b996a561a5957487a396a375a382a3a9839873a2738273527381732173a65395439143635287a175a15471a3716371537143719741973121303210)) = box27686_31_gram346_run0 := by decide +kernel

private def box27686_31_gram346_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram346_run0.bind (run row27686Orientation.signs 9 0x63b8b39898b6968398736352537197318621))).map Grid.toRows)
private def box27686_31_gram346_run32 : Option (Grid 12) := box27686_31_gram346_run32Rows.map Grid.ofRows
private theorem box27686_31_gram346_run32_eq : (box27686_31_gram346_run0.bind (run row27686Orientation.signs 9 0x63b8b39898b6968398736352537197318621)) = box27686_31_gram346_run32 := by decide +kernel

private theorem box27686_31_gram346_run : box27686_31_gram344_right.bind (run row27686Orientation.signs 41 0x63b8b39898b69683987363525371973186212130321086b996a561a5957487a396a375a382a3a9839873a2738273527381732173a65395439143635287a175a15471a3716371537143719741973121303210) = box27686_31_gram346_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x63b8b39898b69683987363525371973186212130321086b996a561a5957487a396a375a382a3a9839873a2738273527381732173a65395439143635287a175a15471a3716371537143719741973121303210 box27686_31_gram346_run0_eq (box27686_31_gram346_run32_eq)

def box27686_31_gram346 : Tree 12 := .close 41 0x63b8b39898b69683987363525371973186212130321086b996a561a5957487a396a375a382a3a9839873a2738273527381732173a65395439143635287a175a15471a3716371537143719741973121303210
private theorem box27686_31_gram346_checked : box27686_31_gram346.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram344_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram346_run (by decide +kernel)

def box27686_31_gram344 : Tree 12 := .split 36 0x21303210a675527381732173763287a191402130321090a3a983217396a198402130321061a5a67521738073a653635284715371a9402130321087a375a3a9832173a073a3717031 1 7 (-80846566055899) box27686_31_gram345 box27686_31_gram346
private theorem box27686_31_gram344_checked : box27686_31_gram344.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram340_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram344_run box27686_31_gram344_left_eq box27686_31_gram344_right_eq box27686_31_gram345_checked box27686_31_gram346_checked

def box27686_31_gram340 : Tree 12 := .split 14 0x98408471a041632087a380a352738073605275a1a471a371a0413210 3 7 (-30487128557609) box27686_31_gram341 box27686_31_gram344
private theorem box27686_31_gram340_checked : box27686_31_gram340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram336_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram340_run box27686_31_gram340_left_eq box27686_31_gram340_right_eq box27686_31_gram341_checked box27686_31_gram344_checked

def box27686_31_gram336 : Tree 12 := .split 23 0x52732173213032102130321084932173507384715371983184314031327087a375a3914375a1a471a37143717031 1 10 (108857933793623) box27686_31_gram337 box27686_31_gram340
private theorem box27686_31_gram336_checked : box27686_31_gram336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram330_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram336_run box27686_31_gram336_left_eq box27686_31_gram336_right_eq box27686_31_gram337_checked box27686_31_gram340_checked

def box27686_31_gram330 : Tree 12 := .split 0 0x0 1 7 (-86448839603444) box27686_31_gram331 box27686_31_gram336
private theorem box27686_31_gram330_checked : box27686_31_gram330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram328_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram330_run box27686_31_gram330_left_eq box27686_31_gram330_right_eq box27686_31_gram331_checked box27686_31_gram336_checked

def box27686_31_gram328 : Tree 12 := .split 7 0x403143714375957475a154a1a471 3 7 (-36345323343147) box27686_31_gram329 box27686_31_gram330
theorem box27686_31_gram328_checked : box27686_31_gram328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram320_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram328_run box27686_31_gram328_left_eq box27686_31_gram328_right_eq box27686_31_gram329_checked box27686_31_gram330_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
