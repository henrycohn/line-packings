module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram561_left.bind (run row27686Orientation.signs 3 0x327075a37031))).map Grid.toRows)
private def box27686_24_gram562_run0 : Option (Grid 12) := box27686_24_gram562_run0Rows.map Grid.ofRows
private theorem box27686_24_gram562_run0_eq : (box27686_24_gram561_left.bind (run row27686Orientation.signs 3 0x327075a37031)) = box27686_24_gram562_run0 := by decide +kernel

private theorem box27686_24_gram562_run : box27686_24_gram561_left.bind (run row27686Orientation.signs 3 0x327075a37031) = box27686_24_gram562_run0 :=
  box27686_24_gram562_run0_eq

private def box27686_24_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram562_run0 0 0 1 7 (-83406183512807) false).map Grid.toRows)
private def box27686_24_gram562_left : Option (Grid 12) := box27686_24_gram562_leftRows.map Grid.ofRows
private theorem box27686_24_gram562_left_eq : splitChild? row27686Orientation.signs box27686_24_gram562_run0 0 0 1 7 (-83406183512807) false = box27686_24_gram562_left := by decide +kernel

private def box27686_24_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram562_run0 0 0 1 7 (-83406183512807) true).map Grid.toRows)
private def box27686_24_gram562_right : Option (Grid 12) := box27686_24_gram562_rightRows.map Grid.ofRows
private theorem box27686_24_gram562_right_eq : splitChild? row27686Orientation.signs box27686_24_gram562_run0 0 0 1 7 (-83406183512807) true = box27686_24_gram562_right := by decide +kernel

private def box27686_24_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram562_left.bind (run row27686Orientation.signs 13 0x6320605252739831503140313270a073914375a1537143717031))).map Grid.toRows)
private def box27686_24_gram563_run0 : Option (Grid 12) := box27686_24_gram563_run0Rows.map Grid.ofRows
private theorem box27686_24_gram563_run0_eq : (box27686_24_gram562_left.bind (run row27686Orientation.signs 13 0x6320605252739831503140313270a073914375a1537143717031)) = box27686_24_gram563_run0 := by decide +kernel

private theorem box27686_24_gram563_run : box27686_24_gram562_left.bind (run row27686Orientation.signs 13 0x6320605252739831503140313270a073914375a1537143717031) = box27686_24_gram563_run0 :=
  box27686_24_gram563_run0_eq

private def box27686_24_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram563_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram563_left : Option (Grid 12) := box27686_24_gram563_leftRows.map Grid.ofRows
private theorem box27686_24_gram563_left_eq : splitChild? row27686Orientation.signs box27686_24_gram563_run0 0 0 1 10 (128860601135484) false = box27686_24_gram563_left := by decide +kernel

private def box27686_24_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram563_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram563_right : Option (Grid 12) := box27686_24_gram563_rightRows.map Grid.ofRows
private theorem box27686_24_gram563_right_eq : splitChild? row27686Orientation.signs box27686_24_gram563_run0 0 0 1 10 (128860601135484) true = box27686_24_gram563_right := by decide +kernel

private def box27686_24_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram563_left.bind (run row27686Orientation.signs 17 0x874184936352a940984080a35273809184715371a041914087a3849375a1a471a371))).map Grid.toRows)
private def box27686_24_gram564_run0 : Option (Grid 12) := box27686_24_gram564_run0Rows.map Grid.ofRows
private theorem box27686_24_gram564_run0_eq : (box27686_24_gram563_left.bind (run row27686Orientation.signs 17 0x874184936352a940984080a35273809184715371a041914087a3849375a1a471a371)) = box27686_24_gram564_run0 := by decide +kernel

private theorem box27686_24_gram564_run : box27686_24_gram563_left.bind (run row27686Orientation.signs 17 0x874184936352a940984080a35273809184715371a041914087a3849375a1a471a371) = box27686_24_gram564_run0 :=
  box27686_24_gram564_run0_eq

private def box27686_24_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram564_run0 0 0 3 7 (-22112221893231) false).map Grid.toRows)
private def box27686_24_gram564_left : Option (Grid 12) := box27686_24_gram564_leftRows.map Grid.ofRows
private theorem box27686_24_gram564_left_eq : splitChild? row27686Orientation.signs box27686_24_gram564_run0 0 0 3 7 (-22112221893231) false = box27686_24_gram564_left := by decide +kernel

private def box27686_24_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram564_run0 0 0 3 7 (-22112221893231) true).map Grid.toRows)
private def box27686_24_gram564_right : Option (Grid 12) := box27686_24_gram564_rightRows.map Grid.ofRows
private theorem box27686_24_gram564_right_eq : splitChild? row27686Orientation.signs box27686_24_gram564_run0 0 0 3 7 (-22112221893231) true = box27686_24_gram564_right := by decide +kernel

private def box27686_24_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram564_left.bind (run row27686Orientation.signs 32 0x769396737692635263b996b8862186b9b39861a598738273527381732173a653635296a13270974061a5a67587a375a392a390a3a983a2735273a653914363527632a37153714371973170313270))).map Grid.toRows)
private def box27686_24_gram565_run0 : Option (Grid 12) := box27686_24_gram565_run0Rows.map Grid.ofRows
private theorem box27686_24_gram565_run0_eq : (box27686_24_gram564_left.bind (run row27686Orientation.signs 32 0x769396737692635263b996b8862186b9b39861a598738273527381732173a653635296a13270974061a5a67587a375a392a390a3a983a2735273a653914363527632a37153714371973170313270)) = box27686_24_gram565_run0 := by decide +kernel

private def box27686_24_gram565_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram565_run0.bind (run row27686Orientation.signs 7 0x769396737692635263b996b88621))).map Grid.toRows)
private def box27686_24_gram565_run32 : Option (Grid 12) := box27686_24_gram565_run32Rows.map Grid.ofRows
private theorem box27686_24_gram565_run32_eq : (box27686_24_gram565_run0.bind (run row27686Orientation.signs 7 0x769396737692635263b996b88621)) = box27686_24_gram565_run32 := by decide +kernel

private theorem box27686_24_gram565_run : box27686_24_gram564_left.bind (run row27686Orientation.signs 39 0x769396737692635263b996b8862186b9b39861a598738273527381732173a653635296a13270974061a5a67587a375a392a390a3a983a2735273a653914363527632a37153714371973170313270) = box27686_24_gram565_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x769396737692635263b996b8862186b9b39861a598738273527381732173a653635296a13270974061a5a67587a375a392a390a3a983a2735273a653914363527632a37153714371973170313270 box27686_24_gram565_run0_eq (box27686_24_gram565_run32_eq)

def box27686_24_gram565 : Tree 12 := .close 39 0x769396737692635263b996b8862186b9b39861a598738273527381732173a653635296a13270974061a5a67587a375a392a390a3a983a2735273a653914363527632a37153714371973170313270
private theorem box27686_24_gram565_checked : box27686_24_gram565.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram564_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram565_run (by decide +kernel)

private def box27686_24_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram564_right.bind (run row27686Orientation.signs 32 0x5493956296b892a3a27352738621321086b961a59873827381732173a653635296a15471537187413270a940974061a5a67597a387a375a390a3a98352738173a073a65363527632a37170313270))).map Grid.toRows)
private def box27686_24_gram566_run0 : Option (Grid 12) := box27686_24_gram566_run0Rows.map Grid.ofRows
private theorem box27686_24_gram566_run0_eq : (box27686_24_gram564_right.bind (run row27686Orientation.signs 32 0x5493956296b892a3a27352738621321086b961a59873827381732173a653635296a15471537187413270a940974061a5a67597a387a375a390a3a98352738173a073a65363527632a37170313270)) = box27686_24_gram566_run0 := by decide +kernel

private def box27686_24_gram566_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram566_run0.bind (run row27686Orientation.signs 7 0x5493956296b892a3a27352738621))).map Grid.toRows)
private def box27686_24_gram566_run32 : Option (Grid 12) := box27686_24_gram566_run32Rows.map Grid.ofRows
private theorem box27686_24_gram566_run32_eq : (box27686_24_gram566_run0.bind (run row27686Orientation.signs 7 0x5493956296b892a3a27352738621)) = box27686_24_gram566_run32 := by decide +kernel

private theorem box27686_24_gram566_run : box27686_24_gram564_right.bind (run row27686Orientation.signs 39 0x5493956296b892a3a27352738621321086b961a59873827381732173a653635296a15471537187413270a940974061a5a67597a387a375a390a3a98352738173a073a65363527632a37170313270) = box27686_24_gram566_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x5493956296b892a3a27352738621321086b961a59873827381732173a653635296a15471537187413270a940974061a5a67597a387a375a390a3a98352738173a073a65363527632a37170313270 box27686_24_gram566_run0_eq (box27686_24_gram566_run32_eq)

def box27686_24_gram566 : Tree 12 := .close 39 0x5493956296b892a3a27352738621321086b961a59873827381732173a653635296a15471537187413270a940974061a5a67597a387a375a390a3a98352738173a073a65363527632a37170313270
private theorem box27686_24_gram566_checked : box27686_24_gram566.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram564_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram566_run (by decide +kernel)

def box27686_24_gram564 : Tree 12 := .split 17 0x874184936352a940984080a35273809184715371a041914087a3849375a1a471a371 3 7 (-22112221893231) box27686_24_gram565 box27686_24_gram566
private theorem box27686_24_gram564_checked : box27686_24_gram564.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram563_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram564_run box27686_24_gram564_left_eq box27686_24_gram564_right_eq box27686_24_gram565_checked box27686_24_gram566_checked

private def box27686_24_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram563_right.bind (run row27686Orientation.signs 9 0x984080a38471a04187a3849375a1a471a371))).map Grid.toRows)
private def box27686_24_gram567_run0 : Option (Grid 12) := box27686_24_gram567_run0Rows.map Grid.ofRows
private theorem box27686_24_gram567_run0_eq : (box27686_24_gram563_right.bind (run row27686Orientation.signs 9 0x984080a38471a04187a3849375a1a471a371)) = box27686_24_gram567_run0 := by decide +kernel

private theorem box27686_24_gram567_run : box27686_24_gram563_right.bind (run row27686Orientation.signs 9 0x984080a38471a04187a3849375a1a471a371) = box27686_24_gram567_run0 :=
  box27686_24_gram567_run0_eq

private def box27686_24_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram567_run0 0 0 3 7 (-22112221893231) false).map Grid.toRows)
private def box27686_24_gram567_left : Option (Grid 12) := box27686_24_gram567_leftRows.map Grid.ofRows
private theorem box27686_24_gram567_left_eq : splitChild? row27686Orientation.signs box27686_24_gram567_run0 0 0 3 7 (-22112221893231) false = box27686_24_gram567_left := by decide +kernel

private def box27686_24_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram567_run0 0 0 3 7 (-22112221893231) true).map Grid.toRows)
private def box27686_24_gram567_right : Option (Grid 12) := box27686_24_gram567_rightRows.map Grid.ofRows
private theorem box27686_24_gram567_right_eq : splitChild? row27686Orientation.signs box27686_24_gram567_run0 0 0 3 7 (-22112221893231) true = box27686_24_gram567_right := by decide +kernel

private def box27686_24_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram567_left.bind (run row27686Orientation.signs 32 0x96b8862186b996b861a5827352732173a653635286219610321086b996b861a5827352732173a65363526052763286219610321086b996b861a5827352732173a6536352605286219610321086b961a5827352732173a65363526052961032102173321061a552732173a653635232106052987395735273917381732173504197315031a94097409140321087939873217390435371a0419731403132709740914087a375a39043a371437197317031))).map Grid.toRows)
private def box27686_24_gram568_run0 : Option (Grid 12) := box27686_24_gram568_run0Rows.map Grid.ofRows
private theorem box27686_24_gram568_run0_eq : (box27686_24_gram567_left.bind (run row27686Orientation.signs 32 0x96b8862186b996b861a5827352732173a653635286219610321086b996b861a5827352732173a65363526052763286219610321086b996b861a5827352732173a6536352605286219610321086b961a5827352732173a65363526052961032102173321061a552732173a653635232106052987395735273917381732173504197315031a94097409140321087939873217390435371a0419731403132709740914087a375a39043a371437197317031)) = box27686_24_gram568_run0 := by decide +kernel

private def box27686_24_gram568_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram568_run0.bind (run row27686Orientation.signs 32 0x96b8862186b996b861a5827352732173a653635286219610321086b996b861a5827352732173a65363526052763286219610321086b996b861a5827352732173a6536352605286219610321086b961a5827352732173a65363526052961032102173321061a552732173a65363523210))).map Grid.toRows)
private def box27686_24_gram568_run32 : Option (Grid 12) := box27686_24_gram568_run32Rows.map Grid.ofRows
private theorem box27686_24_gram568_run32_eq : (box27686_24_gram568_run0.bind (run row27686Orientation.signs 32 0x96b8862186b996b861a5827352732173a653635286219610321086b996b861a5827352732173a65363526052763286219610321086b996b861a5827352732173a6536352605286219610321086b961a5827352732173a65363526052961032102173321061a552732173a65363523210)) = box27686_24_gram568_run32 := by decide +kernel

private def box27686_24_gram568_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram568_run32.bind (run row27686Orientation.signs 24 0x96b8862186b996b861a5827352732173a653635286219610321086b996b861a5827352732173a6536352605276328621))).map Grid.toRows)
private def box27686_24_gram568_run64 : Option (Grid 12) := box27686_24_gram568_run64Rows.map Grid.ofRows
private theorem box27686_24_gram568_run64_eq : (box27686_24_gram568_run32.bind (run row27686Orientation.signs 24 0x96b8862186b996b861a5827352732173a653635286219610321086b996b861a5827352732173a6536352605276328621)) = box27686_24_gram568_run64 := by decide +kernel

private theorem box27686_24_gram568_run : box27686_24_gram567_left.bind (run row27686Orientation.signs 88 0x96b8862186b996b861a5827352732173a653635286219610321086b996b861a5827352732173a65363526052763286219610321086b996b861a5827352732173a6536352605286219610321086b961a5827352732173a65363526052961032102173321061a552732173a653635232106052987395735273917381732173504197315031a94097409140321087939873217390435371a0419731403132709740914087a375a39043a371437197317031) = box27686_24_gram568_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0x96b8862186b996b861a5827352732173a653635286219610321086b996b861a5827352732173a65363526052763286219610321086b996b861a5827352732173a6536352605286219610321086b961a5827352732173a65363526052961032102173321061a552732173a653635232106052987395735273917381732173504197315031a94097409140321087939873217390435371a0419731403132709740914087a375a39043a371437197317031 box27686_24_gram568_run0_eq (run_from_eq row27686Orientation.signs 32 24 0x96b8862186b996b861a5827352732173a653635286219610321086b996b861a5827352732173a65363526052763286219610321086b996b861a5827352732173a6536352605286219610321086b961a5827352732173a65363526052961032102173321061a552732173a65363523210 box27686_24_gram568_run32_eq (box27686_24_gram568_run64_eq))

private def box27686_24_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram568_run64 0 0 1 7 (-89087985715642) false).map Grid.toRows)
private def box27686_24_gram568_left : Option (Grid 12) := box27686_24_gram568_leftRows.map Grid.ofRows
private theorem box27686_24_gram568_left_eq : splitChild? row27686Orientation.signs box27686_24_gram568_run64 0 0 1 7 (-89087985715642) false = box27686_24_gram568_left := by decide +kernel

private def box27686_24_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram568_run64 0 0 1 7 (-89087985715642) true).map Grid.toRows)
private def box27686_24_gram568_right : Option (Grid 12) := box27686_24_gram568_rightRows.map Grid.ofRows
private theorem box27686_24_gram568_right_eq : splitChild? row27686Orientation.signs box27686_24_gram568_run64 0 0 1 7 (-89087985715642) true = box27686_24_gram568_right := by decide +kernel

private def box27686_24_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram568_left.bind (run row27686Orientation.signs 18 0x529696a5a67592a3a693a983a2735273a6539543635275a15471a3716371537143713210))).map Grid.toRows)
private def box27686_24_gram569_run0 : Option (Grid 12) := box27686_24_gram569_run0Rows.map Grid.ofRows
private theorem box27686_24_gram569_run0_eq : (box27686_24_gram568_left.bind (run row27686Orientation.signs 18 0x529696a5a67592a3a693a983a2735273a6539543635275a15471a3716371537143713210)) = box27686_24_gram569_run0 := by decide +kernel

private theorem box27686_24_gram569_run : box27686_24_gram568_left.bind (run row27686Orientation.signs 18 0x529696a5a67592a3a693a983a2735273a6539543635275a15471a3716371537143713210) = box27686_24_gram569_run0 :=
  box27686_24_gram569_run0_eq

def box27686_24_gram569 : Tree 12 := .close 18 0x529696a5a67592a3a693a983a2735273a6539543635275a15471a3716371537143713210
private theorem box27686_24_gram569_checked : box27686_24_gram569.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram568_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram569_run (by decide +kernel)

private def box27686_24_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram568_right.bind (run row27686Orientation.signs 32 0x926592a396739573a27352737692956263525371973196213270a940974091409610921061a575a392a3a27352732173a073a65391439043635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_24_gram570_run0 : Option (Grid 12) := box27686_24_gram570_run0Rows.map Grid.ofRows
private theorem box27686_24_gram570_run0_eq : (box27686_24_gram568_right.bind (run row27686Orientation.signs 32 0x926592a396739573a27352737692956263525371973196213270a940974091409610921061a575a392a3a27352732173a073a65391439043635275a1a471a3716371537143717031)) = box27686_24_gram570_run0 := by decide +kernel

private def box27686_24_gram570_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram570_run0.bind (run row27686Orientation.signs 4 0x926592a396739573))).map Grid.toRows)
private def box27686_24_gram570_run32 : Option (Grid 12) := box27686_24_gram570_run32Rows.map Grid.ofRows
private theorem box27686_24_gram570_run32_eq : (box27686_24_gram570_run0.bind (run row27686Orientation.signs 4 0x926592a396739573)) = box27686_24_gram570_run32 := by decide +kernel

private theorem box27686_24_gram570_run : box27686_24_gram568_right.bind (run row27686Orientation.signs 36 0x926592a396739573a27352737692956263525371973196213270a940974091409610921061a575a392a3a27352732173a073a65391439043635275a1a471a3716371537143717031) = box27686_24_gram570_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x926592a396739573a27352737692956263525371973196213270a940974091409610921061a575a392a3a27352732173a073a65391439043635275a1a471a3716371537143717031 box27686_24_gram570_run0_eq (box27686_24_gram570_run32_eq)

def box27686_24_gram570 : Tree 12 := .close 36 0x926592a396739573a27352737692956263525371973196213270a940974091409610921061a575a392a3a27352732173a073a65391439043635275a1a471a3716371537143717031
private theorem box27686_24_gram570_checked : box27686_24_gram570.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram568_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram570_run (by decide +kernel)

def box27686_24_gram568 : Tree 12 := .split 88 0x96b8862186b996b861a5827352732173a653635286219610321086b996b861a5827352732173a65363526052763286219610321086b996b861a5827352732173a6536352605286219610321086b961a5827352732173a65363526052961032102173321061a552732173a653635232106052987395735273917381732173504197315031a94097409140321087939873217390435371a0419731403132709740914087a375a39043a371437197317031 1 7 (-89087985715642) box27686_24_gram569 box27686_24_gram570
private theorem box27686_24_gram568_checked : box27686_24_gram568.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram567_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram568_run box27686_24_gram568_left_eq box27686_24_gram568_right_eq box27686_24_gram569_checked box27686_24_gram570_checked

private def box27686_24_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram567_right.bind (run row27686Orientation.signs 5 0x527321733270a9407031))).map Grid.toRows)
private def box27686_24_gram571_run0 : Option (Grid 12) := box27686_24_gram571_run0Rows.map Grid.ofRows
private theorem box27686_24_gram571_run0_eq : (box27686_24_gram567_right.bind (run row27686Orientation.signs 5 0x527321733270a9407031)) = box27686_24_gram571_run0 := by decide +kernel

private theorem box27686_24_gram571_run : box27686_24_gram567_right.bind (run row27686Orientation.signs 5 0x527321733270a9407031) = box27686_24_gram571_run0 :=
  box27686_24_gram571_run0_eq

private def box27686_24_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram571_run0 0 0 1 7 (-89087985715642) false).map Grid.toRows)
private def box27686_24_gram571_left : Option (Grid 12) := box27686_24_gram571_leftRows.map Grid.ofRows
private theorem box27686_24_gram571_left_eq : splitChild? row27686Orientation.signs box27686_24_gram571_run0 0 0 1 7 (-89087985715642) false = box27686_24_gram571_left := by decide +kernel

private def box27686_24_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram571_run0 0 0 1 7 (-89087985715642) true).map Grid.toRows)
private def box27686_24_gram571_right : Option (Grid 12) := box27686_24_gram571_rightRows.map Grid.ofRows
private theorem box27686_24_gram571_right_eq : splitChild? row27686Orientation.signs box27686_24_gram571_run0 0 0 1 7 (-89087985715642) true = box27686_24_gram571_right := by decide +kernel

private def box27686_24_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram571_left.bind (run row27686Orientation.signs 31 0x529696a5a69395735273a653635253713270a9409740961061a5a67597a375a392a390a3a983a2735273a6536352605275a1a471a3716371537170313210))).map Grid.toRows)
private def box27686_24_gram572_run0 : Option (Grid 12) := box27686_24_gram572_run0Rows.map Grid.ofRows
private theorem box27686_24_gram572_run0_eq : (box27686_24_gram571_left.bind (run row27686Orientation.signs 31 0x529696a5a69395735273a653635253713270a9409740961061a5a67597a375a392a390a3a983a2735273a6536352605275a1a471a3716371537170313210)) = box27686_24_gram572_run0 := by decide +kernel

private theorem box27686_24_gram572_run : box27686_24_gram571_left.bind (run row27686Orientation.signs 31 0x529696a5a69395735273a653635253713270a9409740961061a5a67597a375a392a390a3a983a2735273a6536352605275a1a471a3716371537170313210) = box27686_24_gram572_run0 :=
  box27686_24_gram572_run0_eq

def box27686_24_gram572 : Tree 12 := .close 31 0x529696a5a69395735273a653635253713270a9409740961061a5a67597a375a392a390a3a983a2735273a6536352605275a1a471a3716371537170313210
private theorem box27686_24_gram572_checked : box27686_24_gram572.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram571_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram572_run (by decide +kernel)

private def box27686_24_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram571_right.bind (run row27686Orientation.signs 32 0x529696a5a67592a3a6939573a2735273a653635253713270a9409740961061a575a390a3a9835273a073a65391436352605275a1a471a37163715371437197317031))).map Grid.toRows)
private def box27686_24_gram573_run0 : Option (Grid 12) := box27686_24_gram573_run0Rows.map Grid.ofRows
private theorem box27686_24_gram573_run0_eq : (box27686_24_gram571_right.bind (run row27686Orientation.signs 32 0x529696a5a67592a3a6939573a2735273a653635253713270a9409740961061a575a390a3a9835273a073a65391436352605275a1a471a37163715371437197317031)) = box27686_24_gram573_run0 := by decide +kernel

private def box27686_24_gram573_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram573_run0.bind (run row27686Orientation.signs 1 0x5296))).map Grid.toRows)
private def box27686_24_gram573_run32 : Option (Grid 12) := box27686_24_gram573_run32Rows.map Grid.ofRows
private theorem box27686_24_gram573_run32_eq : (box27686_24_gram573_run0.bind (run row27686Orientation.signs 1 0x5296)) = box27686_24_gram573_run32 := by decide +kernel

private theorem box27686_24_gram573_run : box27686_24_gram571_right.bind (run row27686Orientation.signs 33 0x529696a5a67592a3a6939573a2735273a653635253713270a9409740961061a575a390a3a9835273a073a65391436352605275a1a471a37163715371437197317031) = box27686_24_gram573_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x529696a5a67592a3a6939573a2735273a653635253713270a9409740961061a575a390a3a9835273a073a65391436352605275a1a471a37163715371437197317031 box27686_24_gram573_run0_eq (box27686_24_gram573_run32_eq)

def box27686_24_gram573 : Tree 12 := .close 33 0x529696a5a67592a3a6939573a2735273a653635253713270a9409740961061a575a390a3a9835273a073a65391436352605275a1a471a37163715371437197317031
private theorem box27686_24_gram573_checked : box27686_24_gram573.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram571_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram573_run (by decide +kernel)

def box27686_24_gram571 : Tree 12 := .split 5 0x527321733270a9407031 1 7 (-89087985715642) box27686_24_gram572 box27686_24_gram573
private theorem box27686_24_gram571_checked : box27686_24_gram571.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram567_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram571_run box27686_24_gram571_left_eq box27686_24_gram571_right_eq box27686_24_gram572_checked box27686_24_gram573_checked

def box27686_24_gram567 : Tree 12 := .split 9 0x984080a38471a04187a3849375a1a471a371 3 7 (-22112221893231) box27686_24_gram568 box27686_24_gram571
private theorem box27686_24_gram567_checked : box27686_24_gram567.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram563_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram567_run box27686_24_gram567_left_eq box27686_24_gram567_right_eq box27686_24_gram568_checked box27686_24_gram571_checked

def box27686_24_gram563 : Tree 12 := .split 13 0x6320605252739831503140313270a073914375a1537143717031 1 10 (128860601135484) box27686_24_gram564 box27686_24_gram567
private theorem box27686_24_gram563_checked : box27686_24_gram563.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram562_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram563_run box27686_24_gram563_left_eq box27686_24_gram563_right_eq box27686_24_gram564_checked box27686_24_gram567_checked

private def box27686_24_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram562_right.bind (run row27686Orientation.signs 18 0x213032102173321021306320321084932173983140312130321021739143437170312130))).map Grid.toRows)
private def box27686_24_gram574_run0 : Option (Grid 12) := box27686_24_gram574_run0Rows.map Grid.ofRows
private theorem box27686_24_gram574_run0_eq : (box27686_24_gram562_right.bind (run row27686Orientation.signs 18 0x213032102173321021306320321084932173983140312130321021739143437170312130)) = box27686_24_gram574_run0 := by decide +kernel

private theorem box27686_24_gram574_run : box27686_24_gram562_right.bind (run row27686Orientation.signs 18 0x213032102173321021306320321084932173983140312130321021739143437170312130) = box27686_24_gram574_run0 :=
  box27686_24_gram574_run0_eq

private def box27686_24_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram574_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram574_left : Option (Grid 12) := box27686_24_gram574_leftRows.map Grid.ofRows
private theorem box27686_24_gram574_left_eq : splitChild? row27686Orientation.signs box27686_24_gram574_run0 0 0 1 10 (128860601135484) false = box27686_24_gram574_left := by decide +kernel

private def box27686_24_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram574_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram574_right : Option (Grid 12) := box27686_24_gram574_rightRows.map Grid.ofRows
private theorem box27686_24_gram574_right_eq : splitChild? row27686Orientation.signs box27686_24_gram574_run0 0 0 1 10 (128860601135484) true = box27686_24_gram574_right := by decide +kernel

private def box27686_24_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram574_left.bind (run row27686Orientation.signs 32 0x98408493984032108493217376322130321021736352a94098402130321052732173807384715371a0412130321087a375a32173a07387a175a1a471a37121303210))).map Grid.toRows)
private def box27686_24_gram575_run0 : Option (Grid 12) := box27686_24_gram575_run0Rows.map Grid.ofRows
private theorem box27686_24_gram575_run0_eq : (box27686_24_gram574_left.bind (run row27686Orientation.signs 32 0x98408493984032108493217376322130321021736352a94098402130321052732173807384715371a0412130321087a375a32173a07387a175a1a471a37121303210)) = box27686_24_gram575_run0 := by decide +kernel

private def box27686_24_gram575_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram575_run0.bind (run row27686Orientation.signs 1 0x9840))).map Grid.toRows)
private def box27686_24_gram575_run32 : Option (Grid 12) := box27686_24_gram575_run32Rows.map Grid.ofRows
private theorem box27686_24_gram575_run32_eq : (box27686_24_gram575_run0.bind (run row27686Orientation.signs 1 0x9840)) = box27686_24_gram575_run32 := by decide +kernel

private theorem box27686_24_gram575_run : box27686_24_gram574_left.bind (run row27686Orientation.signs 33 0x98408493984032108493217376322130321021736352a94098402130321052732173807384715371a0412130321087a375a32173a07387a175a1a471a37121303210) = box27686_24_gram575_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x98408493984032108493217376322130321021736352a94098402130321052732173807384715371a0412130321087a375a32173a07387a175a1a471a37121303210 box27686_24_gram575_run0_eq (box27686_24_gram575_run32_eq)

private def box27686_24_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram575_run32 0 0 3 7 (-22112221893231) false).map Grid.toRows)
private def box27686_24_gram575_left : Option (Grid 12) := box27686_24_gram575_leftRows.map Grid.ofRows
private theorem box27686_24_gram575_left_eq : splitChild? row27686Orientation.signs box27686_24_gram575_run32 0 0 3 7 (-22112221893231) false = box27686_24_gram575_left := by decide +kernel

private def box27686_24_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram575_run32 0 0 3 7 (-22112221893231) true).map Grid.toRows)
private def box27686_24_gram575_right : Option (Grid 12) := box27686_24_gram575_rightRows.map Grid.ofRows
private theorem box27686_24_gram575_right_eq : splitChild? row27686Orientation.signs box27686_24_gram575_run32 0 0 3 7 (-22112221893231) true = box27686_24_gram575_right := by decide +kernel

private def box27686_24_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram575_left.bind (run row27686Orientation.signs 32 0x769396839753769263729562769198618621632121309610321086b996b898b661a592a3a693a9839873a27382735273217360726352605286217621984021309610321086b961a596a3a6938493a98382735273217363526052763270329741504197315031a6216321a940984091402130321061a58493a273527321738073a653765390436352703296a184715371a041403198402130321061a5a67587a375a38493a98352732173a0738073a653914390437032a371537143717031))).map Grid.toRows)
private def box27686_24_gram576_run0 : Option (Grid 12) := box27686_24_gram576_run0Rows.map Grid.ofRows
private theorem box27686_24_gram576_run0_eq : (box27686_24_gram575_left.bind (run row27686Orientation.signs 32 0x769396839753769263729562769198618621632121309610321086b996b898b661a592a3a693a9839873a27382735273217360726352605286217621984021309610321086b961a596a3a6938493a98382735273217363526052763270329741504197315031a6216321a940984091402130321061a58493a273527321738073a653765390436352703296a184715371a041403198402130321061a5a67587a375a38493a98352732173a0738073a653914390437032a371537143717031)) = box27686_24_gram576_run0 := by decide +kernel

private def box27686_24_gram576_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram576_run0.bind (run row27686Orientation.signs 32 0x769396839753769263729562769198618621632121309610321086b996b898b661a592a3a693a9839873a27382735273217360726352605286217621984021309610321086b961a596a3a6938493a98382735273217363526052763270329741504197315031a6216321a940984091402130321061a58493a27352732173))).map Grid.toRows)
private def box27686_24_gram576_run32 : Option (Grid 12) := box27686_24_gram576_run32Rows.map Grid.ofRows
private theorem box27686_24_gram576_run32_eq : (box27686_24_gram576_run0.bind (run row27686Orientation.signs 32 0x769396839753769263729562769198618621632121309610321086b996b898b661a592a3a693a9839873a27382735273217360726352605286217621984021309610321086b961a596a3a6938493a98382735273217363526052763270329741504197315031a6216321a940984091402130321061a58493a27352732173)) = box27686_24_gram576_run32 := by decide +kernel

private def box27686_24_gram576_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram576_run32.bind (run row27686Orientation.signs 31 0x769396839753769263729562769198618621632121309610321086b996b898b661a592a3a693a9839873a273827352732173607263526052862176219840))).map Grid.toRows)
private def box27686_24_gram576_run64 : Option (Grid 12) := box27686_24_gram576_run64Rows.map Grid.ofRows
private theorem box27686_24_gram576_run64_eq : (box27686_24_gram576_run32.bind (run row27686Orientation.signs 31 0x769396839753769263729562769198618621632121309610321086b996b898b661a592a3a693a9839873a273827352732173607263526052862176219840)) = box27686_24_gram576_run64 := by decide +kernel

private theorem box27686_24_gram576_run : box27686_24_gram575_left.bind (run row27686Orientation.signs 95 0x769396839753769263729562769198618621632121309610321086b996b898b661a592a3a693a9839873a27382735273217360726352605286217621984021309610321086b961a596a3a6938493a98382735273217363526052763270329741504197315031a6216321a940984091402130321061a58493a273527321738073a653765390436352703296a184715371a041403198402130321061a5a67587a375a38493a98352732173a0738073a653914390437032a371537143717031) = box27686_24_gram576_run64 :=
  run_from_eq row27686Orientation.signs 32 63 0x769396839753769263729562769198618621632121309610321086b996b898b661a592a3a693a9839873a27382735273217360726352605286217621984021309610321086b961a596a3a6938493a98382735273217363526052763270329741504197315031a6216321a940984091402130321061a58493a273527321738073a653765390436352703296a184715371a041403198402130321061a5a67587a375a38493a98352732173a0738073a653914390437032a371537143717031 box27686_24_gram576_run0_eq (run_from_eq row27686Orientation.signs 32 31 0x769396839753769263729562769198618621632121309610321086b996b898b661a592a3a693a9839873a27382735273217360726352605286217621984021309610321086b961a596a3a6938493a98382735273217363526052763270329741504197315031a6216321a940984091402130321061a58493a27352732173 box27686_24_gram576_run32_eq (box27686_24_gram576_run64_eq))

def box27686_24_gram576 : Tree 12 := .close 95 0x769396839753769263729562769198618621632121309610321086b996b898b661a592a3a693a9839873a27382735273217360726352605286217621984021309610321086b961a596a3a6938493a98382735273217363526052763270329741504197315031a6216321a940984091402130321061a58493a273527321738073a653765390436352703296a184715371a041403198402130321061a5a67587a375a38493a98352732173a0738073a653914390437032a371537143717031
private theorem box27686_24_gram576_checked : box27686_24_gram576.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram575_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram576_run (by decide +kernel)

private def box27686_24_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram575_right.bind (run row27686Orientation.signs 32 0x6490961061a960a996b898b696a564a561a5a675a69398736492956263526052763297414231862191402130321086b996b861a596a392a390a3a9839873a2738273527381732173a653635287a1862198402130321086b961a596a38493a983827352738173217380735073a6539543635296a1547153719741a940984091402130321061a5a67587a375a390a3a98352732173a0738073a653a37163717031))).map Grid.toRows)
private def box27686_24_gram577_run0 : Option (Grid 12) := box27686_24_gram577_run0Rows.map Grid.ofRows
private theorem box27686_24_gram577_run0_eq : (box27686_24_gram575_right.bind (run row27686Orientation.signs 32 0x6490961061a960a996b898b696a564a561a5a675a69398736492956263526052763297414231862191402130321086b996b861a596a392a390a3a9839873a2738273527381732173a653635287a1862198402130321086b961a596a38493a983827352738173217380735073a6539543635296a1547153719741a940984091402130321061a5a67587a375a390a3a98352732173a0738073a653a37163717031)) = box27686_24_gram577_run0 := by decide +kernel

private def box27686_24_gram577_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram577_run0.bind (run row27686Orientation.signs 32 0x6490961061a960a996b898b696a564a561a5a675a69398736492956263526052763297414231862191402130321086b996b861a596a392a390a3a9839873a2738273527381732173a653635287a1862198402130321086b961a596a38493a983))).map Grid.toRows)
private def box27686_24_gram577_run32 : Option (Grid 12) := box27686_24_gram577_run32Rows.map Grid.ofRows
private theorem box27686_24_gram577_run32_eq : (box27686_24_gram577_run0.bind (run row27686Orientation.signs 32 0x6490961061a960a996b898b696a564a561a5a675a69398736492956263526052763297414231862191402130321086b996b861a596a392a390a3a9839873a2738273527381732173a653635287a1862198402130321086b961a596a38493a983)) = box27686_24_gram577_run32 := by decide +kernel

private def box27686_24_gram577_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram577_run32.bind (run row27686Orientation.signs 16 0x6490961061a960a996b898b696a564a561a5a675a69398736492956263526052))).map Grid.toRows)
private def box27686_24_gram577_run64 : Option (Grid 12) := box27686_24_gram577_run64Rows.map Grid.ofRows
private theorem box27686_24_gram577_run64_eq : (box27686_24_gram577_run32.bind (run row27686Orientation.signs 16 0x6490961061a960a996b898b696a564a561a5a675a69398736492956263526052)) = box27686_24_gram577_run64 := by decide +kernel

private theorem box27686_24_gram577_run : box27686_24_gram575_right.bind (run row27686Orientation.signs 80 0x6490961061a960a996b898b696a564a561a5a675a69398736492956263526052763297414231862191402130321086b996b861a596a392a390a3a9839873a2738273527381732173a653635287a1862198402130321086b961a596a38493a983827352738173217380735073a6539543635296a1547153719741a940984091402130321061a5a67587a375a390a3a98352732173a0738073a653a37163717031) = box27686_24_gram577_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0x6490961061a960a996b898b696a564a561a5a675a69398736492956263526052763297414231862191402130321086b996b861a596a392a390a3a9839873a2738273527381732173a653635287a1862198402130321086b961a596a38493a983827352738173217380735073a6539543635296a1547153719741a940984091402130321061a5a67587a375a390a3a98352732173a0738073a653a37163717031 box27686_24_gram577_run0_eq (run_from_eq row27686Orientation.signs 32 16 0x6490961061a960a996b898b696a564a561a5a675a69398736492956263526052763297414231862191402130321086b996b861a596a392a390a3a9839873a2738273527381732173a653635287a1862198402130321086b961a596a38493a983 box27686_24_gram577_run32_eq (box27686_24_gram577_run64_eq))

def box27686_24_gram577 : Tree 12 := .close 80 0x6490961061a960a996b898b696a564a561a5a675a69398736492956263526052763297414231862191402130321086b996b861a596a392a390a3a9839873a2738273527381732173a653635287a1862198402130321086b961a596a38493a983827352738173217380735073a6539543635296a1547153719741a940984091402130321061a5a67587a375a390a3a98352732173a0738073a653a37163717031
private theorem box27686_24_gram577_checked : box27686_24_gram577.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram575_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram577_run (by decide +kernel)

def box27686_24_gram575 : Tree 12 := .split 33 0x98408493984032108493217376322130321021736352a94098402130321052732173807384715371a0412130321087a375a32173a07387a175a1a471a37121303210 3 7 (-22112221893231) box27686_24_gram576 box27686_24_gram577
private theorem box27686_24_gram575_checked : box27686_24_gram575.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram574_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram575_run box27686_24_gram575_left_eq box27686_24_gram575_right_eq box27686_24_gram576_checked box27686_24_gram577_checked

private def box27686_24_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram574_right.bind (run row27686Orientation.signs 32 0xa67584937632984021309610321061a584932173a65363526052503198402130321080a352732173847154715371a0412130321087a32173807387a175a1a471a371))).map Grid.toRows)
private def box27686_24_gram578_run0 : Option (Grid 12) := box27686_24_gram578_run0Rows.map Grid.ofRows
private theorem box27686_24_gram578_run0_eq : (box27686_24_gram574_right.bind (run row27686Orientation.signs 32 0xa67584937632984021309610321061a584932173a65363526052503198402130321080a352732173847154715371a0412130321087a32173807387a175a1a471a371)) = box27686_24_gram578_run0 := by decide +kernel

private def box27686_24_gram578_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram578_run0.bind (run row27686Orientation.signs 1 0xa675))).map Grid.toRows)
private def box27686_24_gram578_run32 : Option (Grid 12) := box27686_24_gram578_run32Rows.map Grid.ofRows
private theorem box27686_24_gram578_run32_eq : (box27686_24_gram578_run0.bind (run row27686Orientation.signs 1 0xa675)) = box27686_24_gram578_run32 := by decide +kernel

private theorem box27686_24_gram578_run : box27686_24_gram574_right.bind (run row27686Orientation.signs 33 0xa67584937632984021309610321061a584932173a65363526052503198402130321080a352732173847154715371a0412130321087a32173807387a175a1a471a371) = box27686_24_gram578_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xa67584937632984021309610321061a584932173a65363526052503198402130321080a352732173847154715371a0412130321087a32173807387a175a1a471a371 box27686_24_gram578_run0_eq (box27686_24_gram578_run32_eq)

private def box27686_24_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram578_run32 0 0 3 7 (-22112221893231) false).map Grid.toRows)
private def box27686_24_gram578_left : Option (Grid 12) := box27686_24_gram578_leftRows.map Grid.ofRows
private theorem box27686_24_gram578_left_eq : splitChild? row27686Orientation.signs box27686_24_gram578_run32 0 0 3 7 (-22112221893231) false = box27686_24_gram578_left := by decide +kernel

private def box27686_24_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram578_run32 0 0 3 7 (-22112221893231) true).map Grid.toRows)
private def box27686_24_gram578_right : Option (Grid 12) := box27686_24_gram578_rightRows.map Grid.ofRows
private theorem box27686_24_gram578_right_eq : splitChild? row27686Orientation.signs box27686_24_gram578_run32 0 0 3 7 (-22112221893231) true = box27686_24_gram578_right := by decide +kernel

private def box27686_24_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram578_left.bind (run row27686Orientation.signs 31 0x5296957492a35273a9539753954395629610321061a592a3a693a27352732173635260526321a940321075a352732173a073507391439043a37153714371))).map Grid.toRows)
private def box27686_24_gram579_run0 : Option (Grid 12) := box27686_24_gram579_run0Rows.map Grid.ofRows
private theorem box27686_24_gram579_run0_eq : (box27686_24_gram578_left.bind (run row27686Orientation.signs 31 0x5296957492a35273a9539753954395629610321061a592a3a693a27352732173635260526321a940321075a352732173a073507391439043a37153714371)) = box27686_24_gram579_run0 := by decide +kernel

private theorem box27686_24_gram579_run : box27686_24_gram578_left.bind (run row27686Orientation.signs 31 0x5296957492a35273a9539753954395629610321061a592a3a693a27352732173635260526321a940321075a352732173a073507391439043a37153714371) = box27686_24_gram579_run0 :=
  box27686_24_gram579_run0_eq

def box27686_24_gram579 : Tree 12 := .close 31 0x5296957492a35273a9539753954395629610321061a592a3a693a27352732173635260526321a940321075a352732173a073507391439043a37153714371
private theorem box27686_24_gram579_checked : box27686_24_gram579.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram578_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram579_run (by decide +kernel)

private def box27686_24_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram578_right.bind (run row27686Orientation.signs 32 0x529696a5957492a3a693a95397539562961096b898b661a592a390a3a69360726352605286217621a940984021309610321086b961a5957496a390a3a6938493a2738273527381732173807376536352605287a182a184719731a940984091402130321087a3a273527381732173a07380735073a37163717031))).map Grid.toRows)
private def box27686_24_gram580_run0 : Option (Grid 12) := box27686_24_gram580_run0Rows.map Grid.ofRows
private theorem box27686_24_gram580_run0_eq : (box27686_24_gram578_right.bind (run row27686Orientation.signs 32 0x529696a5957492a3a693a95397539562961096b898b661a592a390a3a69360726352605286217621a940984021309610321086b961a5957496a390a3a6938493a2738273527381732173807376536352605287a182a184719731a940984091402130321087a3a273527381732173a07380735073a37163717031)) = box27686_24_gram580_run0 := by decide +kernel

private def box27686_24_gram580_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram580_run0.bind (run row27686Orientation.signs 29 0x529696a5957492a3a693a95397539562961096b898b661a592a390a3a69360726352605286217621a940984021309610321086b961a5957496a3))).map Grid.toRows)
private def box27686_24_gram580_run32 : Option (Grid 12) := box27686_24_gram580_run32Rows.map Grid.ofRows
private theorem box27686_24_gram580_run32_eq : (box27686_24_gram580_run0.bind (run row27686Orientation.signs 29 0x529696a5957492a3a693a95397539562961096b898b661a592a390a3a69360726352605286217621a940984021309610321086b961a5957496a3)) = box27686_24_gram580_run32 := by decide +kernel

private theorem box27686_24_gram580_run : box27686_24_gram578_right.bind (run row27686Orientation.signs 61 0x529696a5957492a3a693a95397539562961096b898b661a592a390a3a69360726352605286217621a940984021309610321086b961a5957496a390a3a6938493a2738273527381732173807376536352605287a182a184719731a940984091402130321087a3a273527381732173a07380735073a37163717031) = box27686_24_gram580_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x529696a5957492a3a693a95397539562961096b898b661a592a390a3a69360726352605286217621a940984021309610321086b961a5957496a390a3a6938493a2738273527381732173807376536352605287a182a184719731a940984091402130321087a3a273527381732173a07380735073a37163717031 box27686_24_gram580_run0_eq (box27686_24_gram580_run32_eq)

def box27686_24_gram580 : Tree 12 := .close 61 0x529696a5957492a3a693a95397539562961096b898b661a592a390a3a69360726352605286217621a940984021309610321086b961a5957496a390a3a6938493a2738273527381732173807376536352605287a182a184719731a940984091402130321087a3a273527381732173a07380735073a37163717031
private theorem box27686_24_gram580_checked : box27686_24_gram580.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram578_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram580_run (by decide +kernel)

def box27686_24_gram578 : Tree 12 := .split 33 0xa67584937632984021309610321061a584932173a65363526052503198402130321080a352732173847154715371a0412130321087a32173807387a175a1a471a371 3 7 (-22112221893231) box27686_24_gram579 box27686_24_gram580
private theorem box27686_24_gram578_checked : box27686_24_gram578.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram574_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram578_run box27686_24_gram578_left_eq box27686_24_gram578_right_eq box27686_24_gram579_checked box27686_24_gram580_checked

def box27686_24_gram574 : Tree 12 := .split 18 0x213032102173321021306320321084932173983140312130321021739143437170312130 1 10 (128860601135484) box27686_24_gram575 box27686_24_gram578
private theorem box27686_24_gram574_checked : box27686_24_gram574.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram562_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram574_run box27686_24_gram574_left_eq box27686_24_gram574_right_eq box27686_24_gram575_checked box27686_24_gram578_checked

def box27686_24_gram562 : Tree 12 := .split 3 0x327075a37031 1 7 (-83406183512807) box27686_24_gram563 box27686_24_gram574
theorem box27686_24_gram562_checked : box27686_24_gram562.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram561_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram562_run box27686_24_gram562_left_eq box27686_24_gram562_right_eq box27686_24_gram563_checked box27686_24_gram574_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
