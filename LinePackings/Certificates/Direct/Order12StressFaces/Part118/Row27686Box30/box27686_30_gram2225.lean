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
private theorem box27686_30_gram2225_run : box27686_30_gram2217_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2217_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2217_right

private def box27686_30_gram2225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2217_right 0 0 1 7 (-84639442869885) false).map Grid.toRows)
private def box27686_30_gram2225_left : Option (Grid 12) := box27686_30_gram2225_leftRows.map Grid.ofRows
private theorem box27686_30_gram2225_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2217_right 0 0 1 7 (-84639442869885) false = box27686_30_gram2225_left := by decide +kernel

private def box27686_30_gram2225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2217_right 0 0 1 7 (-84639442869885) true).map Grid.toRows)
private def box27686_30_gram2225_right : Option (Grid 12) := box27686_30_gram2225_rightRows.map Grid.ofRows
private theorem box27686_30_gram2225_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2217_right 0 0 1 7 (-84639442869885) true = box27686_30_gram2225_right := by decide +kernel

private def box27686_30_gram2226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2225_left.bind (run row27686Orientation.signs 16 0x984084938471984084a787a38073a341403187a375a1a471a371637143717031))).map Grid.toRows)
private def box27686_30_gram2226_run0 : Option (Grid 12) := box27686_30_gram2226_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2226_run0_eq : (box27686_30_gram2225_left.bind (run row27686Orientation.signs 16 0x984084938471984084a787a38073a341403187a375a1a471a371637143717031)) = box27686_30_gram2226_run0 := by decide +kernel

private theorem box27686_30_gram2226_run : box27686_30_gram2225_left.bind (run row27686Orientation.signs 16 0x984084938471984084a787a38073a341403187a375a1a471a371637143717031) = box27686_30_gram2226_run0 :=
  box27686_30_gram2226_run0_eq

private def box27686_30_gram2226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2226_run0 0 0 3 7 (27674355206101) false).map Grid.toRows)
private def box27686_30_gram2226_left : Option (Grid 12) := box27686_30_gram2226_leftRows.map Grid.ofRows
private theorem box27686_30_gram2226_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2226_run0 0 0 3 7 (27674355206101) false = box27686_30_gram2226_left := by decide +kernel

private def box27686_30_gram2226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2226_run0 0 0 3 7 (27674355206101) true).map Grid.toRows)
private def box27686_30_gram2226_right : Option (Grid 12) := box27686_30_gram2226_rightRows.map Grid.ofRows
private theorem box27686_30_gram2226_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2226_run0 0 0 3 7 (27674355206101) true = box27686_30_gram2226_right := by decide +kernel

private def box27686_30_gram2227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2226_left.bind (run row27686Orientation.signs 17 0x87939873a940974097a387a390a340313270a9402173a07363725371437170313270))).map Grid.toRows)
private def box27686_30_gram2227_run0 : Option (Grid 12) := box27686_30_gram2227_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2227_run0_eq : (box27686_30_gram2226_left.bind (run row27686Orientation.signs 17 0x87939873a940974097a387a390a340313270a9402173a07363725371437170313270)) = box27686_30_gram2227_run0 := by decide +kernel

private theorem box27686_30_gram2227_run : box27686_30_gram2226_left.bind (run row27686Orientation.signs 17 0x87939873a940974097a387a390a340313270a9402173a07363725371437170313270) = box27686_30_gram2227_run0 :=
  box27686_30_gram2227_run0_eq

private def box27686_30_gram2227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2227_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2227_left : Option (Grid 12) := box27686_30_gram2227_leftRows.map Grid.ofRows
private theorem box27686_30_gram2227_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2227_run0 0 0 1 10 (136536296550634) false = box27686_30_gram2227_left := by decide +kernel

private def box27686_30_gram2227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2227_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2227_right : Option (Grid 12) := box27686_30_gram2227_rightRows.map Grid.ofRows
private theorem box27686_30_gram2227_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2227_run0 0 0 1 10 (136536296550634) true = box27686_30_gram2227_right := by decide +kernel

private def box27686_30_gram2228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2227_left.bind (run row27686Orientation.signs 32 0x218661a521658273817361828261a62186b996b861a598a387a396a3a98398738673a273827352738173a6537692967263525371a34192a0a9409740a67597a387a392a390a3a983a2735273a07375a1a471a371a341))).map Grid.toRows)
private def box27686_30_gram2228_run0 : Option (Grid 12) := box27686_30_gram2228_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2228_run0_eq : (box27686_30_gram2227_left.bind (run row27686Orientation.signs 32 0x218661a521658273817361828261a62186b996b861a598a387a396a3a98398738673a273827352738173a6537692967263525371a34192a0a9409740a67597a387a392a390a3a983a2735273a07375a1a471a371a341)) = box27686_30_gram2228_run0 := by decide +kernel

private def box27686_30_gram2228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2228_run0.bind (run row27686Orientation.signs 11 0x218661a521658273817361828261a62186b996b861a5))).map Grid.toRows)
private def box27686_30_gram2228_run32 : Option (Grid 12) := box27686_30_gram2228_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2228_run32_eq : (box27686_30_gram2228_run0.bind (run row27686Orientation.signs 11 0x218661a521658273817361828261a62186b996b861a5)) = box27686_30_gram2228_run32 := by decide +kernel

private theorem box27686_30_gram2228_run : box27686_30_gram2227_left.bind (run row27686Orientation.signs 43 0x218661a521658273817361828261a62186b996b861a598a387a396a3a98398738673a273827352738173a6537692967263525371a34192a0a9409740a67597a387a392a390a3a983a2735273a07375a1a471a371a341) = box27686_30_gram2228_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x218661a521658273817361828261a62186b996b861a598a387a396a3a98398738673a273827352738173a6537692967263525371a34192a0a9409740a67597a387a392a390a3a983a2735273a07375a1a471a371a341 box27686_30_gram2228_run0_eq (box27686_30_gram2228_run32_eq)

def box27686_30_gram2228 : Tree 12 := .close 43 0x218661a521658273817361828261a62186b996b861a598a387a396a3a98398738673a273827352738173a6537692967263525371a34192a0a9409740a67597a387a392a390a3a983a2735273a07375a1a471a371a341
private theorem box27686_30_gram2228_checked : box27686_30_gram2228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2227_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2228_run (by decide +kernel)

private def box27686_30_gram2229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2227_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a596a39873827363528261a621862186b961a587a396a39873a2738273527381732173a65363525371a341a9409740a67587a390a3a9835273a07375a1a471a341))).map Grid.toRows)
private def box27686_30_gram2229_run0 : Option (Grid 12) := box27686_30_gram2229_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2229_run0_eq : (box27686_30_gram2227_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a596a39873827363528261a621862186b961a587a396a39873a2738273527381732173a65363525371a341a9409740a67587a390a3a9835273a07375a1a471a341)) = box27686_30_gram2229_run0 := by decide +kernel

private def box27686_30_gram2229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2229_run0.bind (run row27686Orientation.signs 5 0x862186b996b898b661a5))).map Grid.toRows)
private def box27686_30_gram2229_run32 : Option (Grid 12) := box27686_30_gram2229_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2229_run32_eq : (box27686_30_gram2229_run0.bind (run row27686Orientation.signs 5 0x862186b996b898b661a5)) = box27686_30_gram2229_run32 := by decide +kernel

private theorem box27686_30_gram2229_run : box27686_30_gram2227_right.bind (run row27686Orientation.signs 37 0x862186b996b898b661a596a39873827363528261a621862186b961a587a396a39873a2738273527381732173a65363525371a341a9409740a67587a390a3a9835273a07375a1a471a341) = box27686_30_gram2229_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x862186b996b898b661a596a39873827363528261a621862186b961a587a396a39873a2738273527381732173a65363525371a341a9409740a67587a390a3a9835273a07375a1a471a341 box27686_30_gram2229_run0_eq (box27686_30_gram2229_run32_eq)

def box27686_30_gram2229 : Tree 12 := .close 37 0x862186b996b898b661a596a39873827363528261a621862186b961a587a396a39873a2738273527381732173a65363525371a341a9409740a67587a390a3a9835273a07375a1a471a341
private theorem box27686_30_gram2229_checked : box27686_30_gram2229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2227_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2229_run (by decide +kernel)

def box27686_30_gram2227 : Tree 12 := .split 17 0x87939873a940974097a387a390a340313270a9402173a07363725371437170313270 1 10 (136536296550634) box27686_30_gram2228 box27686_30_gram2229
private theorem box27686_30_gram2227_checked : box27686_30_gram2227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2226_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2227_run box27686_30_gram2227_left_eq box27686_30_gram2227_right_eq box27686_30_gram2228_checked box27686_30_gram2229_checked

private def box27686_30_gram2230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2226_right.bind (run row27686Orientation.signs 27 0xb193a940b39890a3879381939873a9409740914097a387a390a3a34140313270a9408493a983a07391436372a3715371437170313270))).map Grid.toRows)
private def box27686_30_gram2230_run0 : Option (Grid 12) := box27686_30_gram2230_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2230_run0_eq : (box27686_30_gram2226_right.bind (run row27686Orientation.signs 27 0xb193a940b39890a3879381939873a9409740914097a387a390a3a34140313270a9408493a983a07391436372a3715371437170313270)) = box27686_30_gram2230_run0 := by decide +kernel

private theorem box27686_30_gram2230_run : box27686_30_gram2226_right.bind (run row27686Orientation.signs 27 0xb193a940b39890a3879381939873a9409740914097a387a390a3a34140313270a9408493a983a07391436372a3715371437170313270) = box27686_30_gram2230_run0 :=
  box27686_30_gram2230_run0_eq

private def box27686_30_gram2230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2230_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2230_left : Option (Grid 12) := box27686_30_gram2230_leftRows.map Grid.ofRows
private theorem box27686_30_gram2230_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2230_run0 0 0 1 10 (136536296550634) false = box27686_30_gram2230_left := by decide +kernel

private def box27686_30_gram2230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2230_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2230_right : Option (Grid 12) := box27686_30_gram2230_rightRows.map Grid.ofRows
private theorem box27686_30_gram2230_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2230_run0 0 0 1 10 (136536296550634) true = box27686_30_gram2230_right := by decide +kernel

private def box27686_30_gram2231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2230_left.bind (run row27686Orientation.signs 32 0xb182b1626152b261826186b9b2a8b19852b661a5b265b184917498a397a396a3b2a382a38193a9839873b573a2738273527391732173a6536352ba81b7815371a34132a0a9409740b398b19884a7a675b794917498a397a387a390a3a9835273a07375a1a471a341))).map Grid.toRows)
private def box27686_30_gram2231_run0 : Option (Grid 12) := box27686_30_gram2231_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2231_run0_eq : (box27686_30_gram2230_left.bind (run row27686Orientation.signs 32 0xb182b1626152b261826186b9b2a8b19852b661a5b265b184917498a397a396a3b2a382a38193a9839873b573a2738273527391732173a6536352ba81b7815371a34132a0a9409740b398b19884a7a675b794917498a397a387a390a3a9835273a07375a1a471a341)) = box27686_30_gram2231_run0 := by decide +kernel

private def box27686_30_gram2231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2231_run0.bind (run row27686Orientation.signs 20 0xb182b1626152b261826186b9b2a8b19852b661a5b265b184917498a397a396a3b2a382a38193a983))).map Grid.toRows)
private def box27686_30_gram2231_run32 : Option (Grid 12) := box27686_30_gram2231_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2231_run32_eq : (box27686_30_gram2231_run0.bind (run row27686Orientation.signs 20 0xb182b1626152b261826186b9b2a8b19852b661a5b265b184917498a397a396a3b2a382a38193a983)) = box27686_30_gram2231_run32 := by decide +kernel

private theorem box27686_30_gram2231_run : box27686_30_gram2230_left.bind (run row27686Orientation.signs 52 0xb182b1626152b261826186b9b2a8b19852b661a5b265b184917498a397a396a3b2a382a38193a9839873b573a2738273527391732173a6536352ba81b7815371a34132a0a9409740b398b19884a7a675b794917498a397a387a390a3a9835273a07375a1a471a341) = box27686_30_gram2231_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xb182b1626152b261826186b9b2a8b19852b661a5b265b184917498a397a396a3b2a382a38193a9839873b573a2738273527391732173a6536352ba81b7815371a34132a0a9409740b398b19884a7a675b794917498a397a387a390a3a9835273a07375a1a471a341 box27686_30_gram2231_run0_eq (box27686_30_gram2231_run32_eq)

def box27686_30_gram2231 : Tree 12 := .close 52 0xb182b1626152b261826186b9b2a8b19852b661a5b265b184917498a397a396a3b2a382a38193a9839873b573a2738273527391732173a6536352ba81b7815371a34132a0a9409740b398b19884a7a675b794917498a397a387a390a3a9835273a07375a1a471a341
private theorem box27686_30_gram2231_checked : box27686_30_gram2231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2230_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2231_run (by decide +kernel)

private def box27686_30_gram2232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2230_right.bind (run row27686Orientation.signs 32 0x52b6b586b2a3b573ba81b781862132a086b9b398b19861a5b79498a396a387938193a98397839873a273827352732173a65363525371a341a9409740a67587a390a3a9835273a07385a175a1a471a341))).map Grid.toRows)
private def box27686_30_gram2232_run0 : Option (Grid 12) := box27686_30_gram2232_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2232_run0_eq : (box27686_30_gram2230_right.bind (run row27686Orientation.signs 32 0x52b6b586b2a3b573ba81b781862132a086b9b398b19861a5b79498a396a387938193a98397839873a273827352732173a65363525371a341a9409740a67587a390a3a9835273a07385a175a1a471a341)) = box27686_30_gram2232_run0 := by decide +kernel

private def box27686_30_gram2232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2232_run0.bind (run row27686Orientation.signs 8 0x52b6b586b2a3b573ba81b781862132a0))).map Grid.toRows)
private def box27686_30_gram2232_run32 : Option (Grid 12) := box27686_30_gram2232_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2232_run32_eq : (box27686_30_gram2232_run0.bind (run row27686Orientation.signs 8 0x52b6b586b2a3b573ba81b781862132a0)) = box27686_30_gram2232_run32 := by decide +kernel

private theorem box27686_30_gram2232_run : box27686_30_gram2230_right.bind (run row27686Orientation.signs 40 0x52b6b586b2a3b573ba81b781862132a086b9b398b19861a5b79498a396a387938193a98397839873a273827352732173a65363525371a341a9409740a67587a390a3a9835273a07385a175a1a471a341) = box27686_30_gram2232_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x52b6b586b2a3b573ba81b781862132a086b9b398b19861a5b79498a396a387938193a98397839873a273827352732173a65363525371a341a9409740a67587a390a3a9835273a07385a175a1a471a341 box27686_30_gram2232_run0_eq (box27686_30_gram2232_run32_eq)

def box27686_30_gram2232 : Tree 12 := .close 40 0x52b6b586b2a3b573ba81b781862132a086b9b398b19861a5b79498a396a387938193a98397839873a273827352732173a65363525371a341a9409740a67587a390a3a9835273a07385a175a1a471a341
private theorem box27686_30_gram2232_checked : box27686_30_gram2232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2230_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2232_run (by decide +kernel)

def box27686_30_gram2230 : Tree 12 := .split 27 0xb193a940b39890a3879381939873a9409740914097a387a390a3a34140313270a9408493a983a07391436372a3715371437170313270 1 10 (136536296550634) box27686_30_gram2231 box27686_30_gram2232
private theorem box27686_30_gram2230_checked : box27686_30_gram2230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2226_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2230_run box27686_30_gram2230_left_eq box27686_30_gram2230_right_eq box27686_30_gram2231_checked box27686_30_gram2232_checked

def box27686_30_gram2226 : Tree 12 := .split 16 0x984084938471984084a787a38073a341403187a375a1a471a371637143717031 3 7 (27674355206101) box27686_30_gram2227 box27686_30_gram2230
private theorem box27686_30_gram2226_checked : box27686_30_gram2226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2225_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2226_run box27686_30_gram2226_left_eq box27686_30_gram2226_right_eq box27686_30_gram2227_checked box27686_30_gram2230_checked

private def box27686_30_gram2233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2225_right.bind (run row27686Orientation.signs 8 0x87a3a341403187a175a1a47143717031))).map Grid.toRows)
private def box27686_30_gram2233_run0 : Option (Grid 12) := box27686_30_gram2233_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2233_run0_eq : (box27686_30_gram2225_right.bind (run row27686Orientation.signs 8 0x87a3a341403187a175a1a47143717031)) = box27686_30_gram2233_run0 := by decide +kernel

private theorem box27686_30_gram2233_run : box27686_30_gram2225_right.bind (run row27686Orientation.signs 8 0x87a3a341403187a175a1a47143717031) = box27686_30_gram2233_run0 :=
  box27686_30_gram2233_run0_eq

private def box27686_30_gram2233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2233_run0 0 0 3 7 (27674355206101) false).map Grid.toRows)
private def box27686_30_gram2233_left : Option (Grid 12) := box27686_30_gram2233_leftRows.map Grid.ofRows
private theorem box27686_30_gram2233_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2233_run0 0 0 3 7 (27674355206101) false = box27686_30_gram2233_left := by decide +kernel

private def box27686_30_gram2233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2233_run0 0 0 3 7 (27674355206101) true).map Grid.toRows)
private def box27686_30_gram2233_right : Option (Grid 12) := box27686_30_gram2233_rightRows.map Grid.ofRows
private theorem box27686_30_gram2233_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2233_run0 0 0 3 7 (27674355206101) true = box27686_30_gram2233_right := by decide +kernel

private def box27686_30_gram2234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2233_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5987376a29731a621a9409740914061a5a621984061a587a390a38493a27321738073a65363528471a341973140313270a940984084a787a35273a073807391436372a3715371437170313270))).map Grid.toRows)
private def box27686_30_gram2234_run0 : Option (Grid 12) := box27686_30_gram2234_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2234_run0_eq : (box27686_30_gram2233_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5987376a29731a621a9409740914061a5a621984061a587a390a38493a27321738073a65363528471a341973140313270a940984084a787a35273a073807391436372a3715371437170313270)) = box27686_30_gram2234_run0 := by decide +kernel

private def box27686_30_gram2234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2234_run0.bind (run row27686Orientation.signs 15 0x61a5a62161a5a62161a5a62161a5a62161a5987376a29731a621a9409740))).map Grid.toRows)
private def box27686_30_gram2234_run32 : Option (Grid 12) := box27686_30_gram2234_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2234_run32_eq : (box27686_30_gram2234_run0.bind (run row27686Orientation.signs 15 0x61a5a62161a5a62161a5a62161a5a62161a5987376a29731a621a9409740)) = box27686_30_gram2234_run32 := by decide +kernel

private theorem box27686_30_gram2234_run : box27686_30_gram2233_left.bind (run row27686Orientation.signs 47 0x61a5a62161a5a62161a5a62161a5a62161a5987376a29731a621a9409740914061a5a621984061a587a390a38493a27321738073a65363528471a341973140313270a940984084a787a35273a073807391436372a3715371437170313270) = box27686_30_gram2234_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x61a5a62161a5a62161a5a62161a5a62161a5987376a29731a621a9409740914061a5a621984061a587a390a38493a27321738073a65363528471a341973140313270a940984084a787a35273a073807391436372a3715371437170313270 box27686_30_gram2234_run0_eq (box27686_30_gram2234_run32_eq)

private def box27686_30_gram2234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2234_run32 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2234_left : Option (Grid 12) := box27686_30_gram2234_leftRows.map Grid.ofRows
private theorem box27686_30_gram2234_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2234_run32 0 0 1 10 (136536296550634) false = box27686_30_gram2234_left := by decide +kernel

private def box27686_30_gram2234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2234_run32 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2234_right : Option (Grid 12) := box27686_30_gram2234_rightRows.map Grid.ofRows
private theorem box27686_30_gram2234_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2234_run32 0 0 1 10 (136536296550634) true = box27686_30_gram2234_right := by decide +kernel

private def box27686_30_gram2235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2234_left.bind (run row27686Orientation.signs 32 0x7183817381628732826186b996b861a59873827381739671a6218621762182709740914086b982a761a597a387a390a380a3a983a273a073807387a182a19671a371a341a6217621))).map Grid.toRows)
private def box27686_30_gram2235_run0 : Option (Grid 12) := box27686_30_gram2235_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2235_run0_eq : (box27686_30_gram2234_left.bind (run row27686Orientation.signs 32 0x7183817381628732826186b996b861a59873827381739671a6218621762182709740914086b982a761a597a387a390a380a3a983a273a073807387a182a19671a371a341a6217621)) = box27686_30_gram2235_run0 := by decide +kernel

private def box27686_30_gram2235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2235_run0.bind (run row27686Orientation.signs 4 0x7183817381628732))).map Grid.toRows)
private def box27686_30_gram2235_run32 : Option (Grid 12) := box27686_30_gram2235_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2235_run32_eq : (box27686_30_gram2235_run0.bind (run row27686Orientation.signs 4 0x7183817381628732)) = box27686_30_gram2235_run32 := by decide +kernel

private theorem box27686_30_gram2235_run : box27686_30_gram2234_left.bind (run row27686Orientation.signs 36 0x7183817381628732826186b996b861a59873827381739671a6218621762182709740914086b982a761a597a387a390a380a3a983a273a073807387a182a19671a371a341a6217621) = box27686_30_gram2235_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x7183817381628732826186b996b861a59873827381739671a6218621762182709740914086b982a761a597a387a390a380a3a983a273a073807387a182a19671a371a341a6217621 box27686_30_gram2235_run0_eq (box27686_30_gram2235_run32_eq)

def box27686_30_gram2235 : Tree 12 := .close 36 0x7183817381628732826186b996b861a59873827381739671a6218621762182709740914086b982a761a597a387a390a380a3a983a273a073807387a182a19671a371a341a6217621
private theorem box27686_30_gram2235_checked : box27686_30_gram2235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2234_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2235_run (by decide +kernel)

private def box27686_30_gram2236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2234_right.bind (run row27686Orientation.signs 32 0x64a0a6906490a94060a996b898b690a3a9839873a940974086b996b898b690a39873605296716471a051503186217621a9409740914086b961a587a390a3987382735273817387a164a196715371a341a6217621a9409740914064a561a5a67587a390a3a983a2738173a073507387a175a182a1a471a341a621))).map Grid.toRows)
private def box27686_30_gram2236_run0 : Option (Grid 12) := box27686_30_gram2236_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2236_run0_eq : (box27686_30_gram2234_right.bind (run row27686Orientation.signs 32 0x64a0a6906490a94060a996b898b690a3a9839873a940974086b996b898b690a39873605296716471a051503186217621a9409740914086b961a587a390a3987382735273817387a164a196715371a341a6217621a9409740914064a561a5a67587a390a3a983a2738173a073507387a175a182a1a471a341a621)) = box27686_30_gram2236_run0 := by decide +kernel

private def box27686_30_gram2236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2236_run0.bind (run row27686Orientation.signs 29 0x64a0a6906490a94060a996b898b690a3a9839873a940974086b996b898b690a39873605296716471a051503186217621a9409740914086b961a5))).map Grid.toRows)
private def box27686_30_gram2236_run32 : Option (Grid 12) := box27686_30_gram2236_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2236_run32_eq : (box27686_30_gram2236_run0.bind (run row27686Orientation.signs 29 0x64a0a6906490a94060a996b898b690a3a9839873a940974086b996b898b690a39873605296716471a051503186217621a9409740914086b961a5)) = box27686_30_gram2236_run32 := by decide +kernel

private theorem box27686_30_gram2236_run : box27686_30_gram2234_right.bind (run row27686Orientation.signs 61 0x64a0a6906490a94060a996b898b690a3a9839873a940974086b996b898b690a39873605296716471a051503186217621a9409740914086b961a587a390a3987382735273817387a164a196715371a341a6217621a9409740914064a561a5a67587a390a3a983a2738173a073507387a175a182a1a471a341a621) = box27686_30_gram2236_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x64a0a6906490a94060a996b898b690a3a9839873a940974086b996b898b690a39873605296716471a051503186217621a9409740914086b961a587a390a3987382735273817387a164a196715371a341a6217621a9409740914064a561a5a67587a390a3a983a2738173a073507387a175a182a1a471a341a621 box27686_30_gram2236_run0_eq (box27686_30_gram2236_run32_eq)

def box27686_30_gram2236 : Tree 12 := .close 61 0x64a0a6906490a94060a996b898b690a3a9839873a940974086b996b898b690a39873605296716471a051503186217621a9409740914086b961a587a390a3987382735273817387a164a196715371a341a6217621a9409740914064a561a5a67587a390a3a983a2738173a073507387a175a182a1a471a341a621
private theorem box27686_30_gram2236_checked : box27686_30_gram2236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2234_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2236_run (by decide +kernel)

def box27686_30_gram2234 : Tree 12 := .split 47 0x61a5a62161a5a62161a5a62161a5a62161a5987376a29731a621a9409740914061a5a621984061a587a390a38493a27321738073a65363528471a341973140313270a940984084a787a35273a073807391436372a3715371437170313270 1 10 (136536296550634) box27686_30_gram2235 box27686_30_gram2236
private theorem box27686_30_gram2234_checked : box27686_30_gram2234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2233_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2234_run box27686_30_gram2234_left_eq box27686_30_gram2234_right_eq box27686_30_gram2235_checked box27686_30_gram2236_checked

private def box27686_30_gram2237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2233_right.bind (run row27686Orientation.signs 32 0x86b961a59671a621762161a5a62161a5a62161a5a62161a5a621914061a59873a94097409731a621984061a590a38493a983a27382732173a65376536352847140313270a940984084a787a35273a073807391436372a3715371437170313270))).map Grid.toRows)
private def box27686_30_gram2237_run0 : Option (Grid 12) := box27686_30_gram2237_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2237_run0_eq : (box27686_30_gram2233_right.bind (run row27686Orientation.signs 32 0x86b961a59671a621762161a5a62161a5a62161a5a62161a5a621914061a59873a94097409731a621984061a590a38493a983a27382732173a65376536352847140313270a940984084a787a35273a073807391436372a3715371437170313270)) = box27686_30_gram2237_run0 := by decide +kernel

private def box27686_30_gram2237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2237_run0.bind (run row27686Orientation.signs 16 0x86b961a59671a621762161a5a62161a5a62161a5a62161a5a621914061a59873))).map Grid.toRows)
private def box27686_30_gram2237_run32 : Option (Grid 12) := box27686_30_gram2237_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2237_run32_eq : (box27686_30_gram2237_run0.bind (run row27686Orientation.signs 16 0x86b961a59671a621762161a5a62161a5a62161a5a62161a5a621914061a59873)) = box27686_30_gram2237_run32 := by decide +kernel

private theorem box27686_30_gram2237_run : box27686_30_gram2233_right.bind (run row27686Orientation.signs 48 0x86b961a59671a621762161a5a62161a5a62161a5a62161a5a621914061a59873a94097409731a621984061a590a38493a983a27382732173a65376536352847140313270a940984084a787a35273a073807391436372a3715371437170313270) = box27686_30_gram2237_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x86b961a59671a621762161a5a62161a5a62161a5a62161a5a621914061a59873a94097409731a621984061a590a38493a983a27382732173a65376536352847140313270a940984084a787a35273a073807391436372a3715371437170313270 box27686_30_gram2237_run0_eq (box27686_30_gram2237_run32_eq)

private def box27686_30_gram2237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2237_run32 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2237_left : Option (Grid 12) := box27686_30_gram2237_leftRows.map Grid.ofRows
private theorem box27686_30_gram2237_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2237_run32 0 0 1 10 (136536296550634) false = box27686_30_gram2237_left := by decide +kernel

private def box27686_30_gram2237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2237_run32 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2237_right : Option (Grid 12) := box27686_30_gram2237_rightRows.map Grid.ofRows
private theorem box27686_30_gram2237_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2237_run32 0 0 1 10 (136536296550634) true = box27686_30_gram2237_right := by decide +kernel

private def box27686_30_gram2238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2237_left.bind (run row27686Orientation.signs 18 0x8162826186b996b861a58193987382739671a6218621827061a587a380a3a371a341a621))).map Grid.toRows)
private def box27686_30_gram2238_run0 : Option (Grid 12) := box27686_30_gram2238_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2238_run0_eq : (box27686_30_gram2237_left.bind (run row27686Orientation.signs 18 0x8162826186b996b861a58193987382739671a6218621827061a587a380a3a371a341a621)) = box27686_30_gram2238_run0 := by decide +kernel

private theorem box27686_30_gram2238_run : box27686_30_gram2237_left.bind (run row27686Orientation.signs 18 0x8162826186b996b861a58193987382739671a6218621827061a587a380a3a371a341a621) = box27686_30_gram2238_run0 :=
  box27686_30_gram2238_run0_eq

def box27686_30_gram2238 : Tree 12 := .close 18 0x8162826186b996b861a58193987382739671a6218621827061a587a380a3a371a341a621
private theorem box27686_30_gram2238_checked : box27686_30_gram2238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2237_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2238_run (by decide +kernel)

private def box27686_30_gram2239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2237_right.bind (run row27686Orientation.signs 32 0x409884a798b6987380738732967182614031862176219740914086b996b843a761a587a390a3987382738173914396718261a3414031a62186217621a9409740914086b943a761a587a390a3a983a273a07387a19671a4718261a341a621))).map Grid.toRows)
private def box27686_30_gram2239_run0 : Option (Grid 12) := box27686_30_gram2239_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2239_run0_eq : (box27686_30_gram2237_right.bind (run row27686Orientation.signs 32 0x409884a798b6987380738732967182614031862176219740914086b996b843a761a587a390a3987382738173914396718261a3414031a62186217621a9409740914086b943a761a587a390a3a983a273a07387a19671a4718261a341a621)) = box27686_30_gram2239_run0 := by decide +kernel

private def box27686_30_gram2239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2239_run0.bind (run row27686Orientation.signs 15 0x409884a798b6987380738732967182614031862176219740914086b996b8))).map Grid.toRows)
private def box27686_30_gram2239_run32 : Option (Grid 12) := box27686_30_gram2239_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2239_run32_eq : (box27686_30_gram2239_run0.bind (run row27686Orientation.signs 15 0x409884a798b6987380738732967182614031862176219740914086b996b8)) = box27686_30_gram2239_run32 := by decide +kernel

private theorem box27686_30_gram2239_run : box27686_30_gram2237_right.bind (run row27686Orientation.signs 47 0x409884a798b6987380738732967182614031862176219740914086b996b843a761a587a390a3987382738173914396718261a3414031a62186217621a9409740914086b943a761a587a390a3a983a273a07387a19671a4718261a341a621) = box27686_30_gram2239_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x409884a798b6987380738732967182614031862176219740914086b996b843a761a587a390a3987382738173914396718261a3414031a62186217621a9409740914086b943a761a587a390a3a983a273a07387a19671a4718261a341a621 box27686_30_gram2239_run0_eq (box27686_30_gram2239_run32_eq)

def box27686_30_gram2239 : Tree 12 := .close 47 0x409884a798b6987380738732967182614031862176219740914086b996b843a761a587a390a3987382738173914396718261a3414031a62186217621a9409740914086b943a761a587a390a3a983a273a07387a19671a4718261a341a621
private theorem box27686_30_gram2239_checked : box27686_30_gram2239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2237_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2239_run (by decide +kernel)

def box27686_30_gram2237 : Tree 12 := .split 48 0x86b961a59671a621762161a5a62161a5a62161a5a62161a5a621914061a59873a94097409731a621984061a590a38493a983a27382732173a65376536352847140313270a940984084a787a35273a073807391436372a3715371437170313270 1 10 (136536296550634) box27686_30_gram2238 box27686_30_gram2239
private theorem box27686_30_gram2237_checked : box27686_30_gram2237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2233_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2237_run box27686_30_gram2237_left_eq box27686_30_gram2237_right_eq box27686_30_gram2238_checked box27686_30_gram2239_checked

def box27686_30_gram2233 : Tree 12 := .split 8 0x87a3a341403187a175a1a47143717031 3 7 (27674355206101) box27686_30_gram2234 box27686_30_gram2237
private theorem box27686_30_gram2233_checked : box27686_30_gram2233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2225_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2233_run box27686_30_gram2233_left_eq box27686_30_gram2233_right_eq box27686_30_gram2234_checked box27686_30_gram2237_checked

def box27686_30_gram2225 : Tree 12 := .split 0 0x0 1 7 (-84639442869885) box27686_30_gram2226 box27686_30_gram2233
theorem box27686_30_gram2225_checked : box27686_30_gram2225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2217_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2225_run box27686_30_gram2225_left_eq box27686_30_gram2225_right_eq box27686_30_gram2226_checked box27686_30_gram2233_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
