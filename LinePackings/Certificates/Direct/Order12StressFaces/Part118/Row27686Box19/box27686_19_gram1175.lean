module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram1175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1174_left.bind (run row27686Orientation.signs 4 0xa051507375a1a941))).map Grid.toRows)
private def box27686_19_gram1175_run0 : Option (Grid 12) := box27686_19_gram1175_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1175_run0_eq : (box27686_19_gram1174_left.bind (run row27686Orientation.signs 4 0xa051507375a1a941)) = box27686_19_gram1175_run0 := by decide +kernel

private theorem box27686_19_gram1175_run : box27686_19_gram1174_left.bind (run row27686Orientation.signs 4 0xa051507375a1a941) = box27686_19_gram1175_run0 :=
  box27686_19_gram1175_run0_eq

private def box27686_19_gram1175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1175_run0 0 0 3 7 (52854312531021) false).map Grid.toRows)
private def box27686_19_gram1175_left : Option (Grid 12) := box27686_19_gram1175_leftRows.map Grid.ofRows
private theorem box27686_19_gram1175_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1175_run0 0 0 3 7 (52854312531021) false = box27686_19_gram1175_left := by decide +kernel

private def box27686_19_gram1175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1175_run0 0 0 3 7 (52854312531021) true).map Grid.toRows)
private def box27686_19_gram1175_right : Option (Grid 12) := box27686_19_gram1175_rightRows.map Grid.ofRows
private theorem box27686_19_gram1175_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1175_run0 0 0 3 7 (52854312531021) true = box27686_19_gram1175_right := by decide +kernel

private def box27686_19_gram1176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1175_left.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_19_gram1176_run0 : Option (Grid 12) := box27686_19_gram1176_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1176_run0_eq : (box27686_19_gram1175_left.bind (run row27686Orientation.signs 1 0x9230)) = box27686_19_gram1176_run0 := by decide +kernel

private theorem box27686_19_gram1176_run : box27686_19_gram1175_left.bind (run row27686Orientation.signs 1 0x9230) = box27686_19_gram1176_run0 :=
  box27686_19_gram1176_run0_eq

private def box27686_19_gram1176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1176_run0 0 0 1 7 (-81242858479229) false).map Grid.toRows)
private def box27686_19_gram1176_left : Option (Grid 12) := box27686_19_gram1176_leftRows.map Grid.ofRows
private theorem box27686_19_gram1176_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1176_run0 0 0 1 7 (-81242858479229) false = box27686_19_gram1176_left := by decide +kernel

private def box27686_19_gram1176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1176_run0 0 0 1 7 (-81242858479229) true).map Grid.toRows)
private def box27686_19_gram1176_right : Option (Grid 12) := box27686_19_gram1176_rightRows.map Grid.ofRows
private theorem box27686_19_gram1176_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1176_run0 0 0 1 7 (-81242858479229) true = box27686_19_gram1176_right := by decide +kernel

private def box27686_19_gram1177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1176_left.bind (run row27686Orientation.signs 32 0xb753b562b732b2813270b398b19852b6b2657094b1849174819397839873b573b2738273917387a1b7819740b7a8b398b19884a7917481939783987387a1ba81a481874190319740b198b19381939173917497839873907387a18471b398849381939783987398719740914087a3527321735371a34140313270914375a1a471437197317031))).map Grid.toRows)
private def box27686_19_gram1177_run0 : Option (Grid 12) := box27686_19_gram1177_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1177_run0_eq : (box27686_19_gram1176_left.bind (run row27686Orientation.signs 32 0xb753b562b732b2813270b398b19852b6b2657094b1849174819397839873b573b2738273917387a1b7819740b7a8b398b19884a7917481939783987387a1ba81a481874190319740b198b19381939173917497839873907387a18471b398849381939783987398719740914087a3527321735371a34140313270914375a1a471437197317031)) = box27686_19_gram1177_run0 := by decide +kernel

private def box27686_19_gram1177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1177_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b2813270b398b19852b6b2657094b1849174819397839873b573b2738273917387a1b7819740b7a8b398b19884a7917481939783987387a1ba81a48187419031))).map Grid.toRows)
private def box27686_19_gram1177_run32 : Option (Grid 12) := box27686_19_gram1177_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1177_run32_eq : (box27686_19_gram1177_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b2813270b398b19852b6b2657094b1849174819397839873b573b2738273917387a1b7819740b7a8b398b19884a7917481939783987387a1ba81a48187419031)) = box27686_19_gram1177_run32 := by decide +kernel

private def box27686_19_gram1177_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1177_run32.bind (run row27686Orientation.signs 3 0xb753b562b732))).map Grid.toRows)
private def box27686_19_gram1177_run64 : Option (Grid 12) := box27686_19_gram1177_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1177_run64_eq : (box27686_19_gram1177_run32.bind (run row27686Orientation.signs 3 0xb753b562b732)) = box27686_19_gram1177_run64 := by decide +kernel

private theorem box27686_19_gram1177_run : box27686_19_gram1176_left.bind (run row27686Orientation.signs 67 0xb753b562b732b2813270b398b19852b6b2657094b1849174819397839873b573b2738273917387a1b7819740b7a8b398b19884a7917481939783987387a1ba81a481874190319740b198b19381939173917497839873907387a18471b398849381939783987398719740914087a3527321735371a34140313270914375a1a471437197317031) = box27686_19_gram1177_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0xb753b562b732b2813270b398b19852b6b2657094b1849174819397839873b573b2738273917387a1b7819740b7a8b398b19884a7917481939783987387a1ba81a481874190319740b198b19381939173917497839873907387a18471b398849381939783987398719740914087a3527321735371a34140313270914375a1a471437197317031 box27686_19_gram1177_run0_eq (run_from_eq row27686Orientation.signs 32 3 0xb753b562b732b2813270b398b19852b6b2657094b1849174819397839873b573b2738273917387a1b7819740b7a8b398b19884a7917481939783987387a1ba81a48187419031 box27686_19_gram1177_run32_eq (box27686_19_gram1177_run64_eq))

def box27686_19_gram1177 : Tree 12 := .close 67 0xb753b562b732b2813270b398b19852b6b2657094b1849174819397839873b573b2738273917387a1b7819740b7a8b398b19884a7917481939783987387a1ba81a481874190319740b198b19381939173917497839873907387a18471b398849381939783987398719740914087a3527321735371a34140313270914375a1a471437197317031
private theorem box27686_19_gram1177_checked : box27686_19_gram1177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1176_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1177_run (by decide +kernel)

private def box27686_19_gram1178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1176_right.bind (run row27686Orientation.signs 28 0x8493819398738471984084a78793849380739871a9409740914087a32173a0736372a34150419731403132709143a4715471a37143717031))).map Grid.toRows)
private def box27686_19_gram1178_run0 : Option (Grid 12) := box27686_19_gram1178_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1178_run0_eq : (box27686_19_gram1176_right.bind (run row27686Orientation.signs 28 0x8493819398738471984084a78793849380739871a9409740914087a32173a0736372a34150419731403132709143a4715471a37143717031)) = box27686_19_gram1178_run0 := by decide +kernel

private theorem box27686_19_gram1178_run : box27686_19_gram1176_right.bind (run row27686Orientation.signs 28 0x8493819398738471984084a78793849380739871a9409740914087a32173a0736372a34150419731403132709143a4715471a37143717031) = box27686_19_gram1178_run0 :=
  box27686_19_gram1178_run0_eq

private def box27686_19_gram1178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1178_run0 0 0 1 10 (127148088925996) false).map Grid.toRows)
private def box27686_19_gram1178_left : Option (Grid 12) := box27686_19_gram1178_leftRows.map Grid.ofRows
private theorem box27686_19_gram1178_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1178_run0 0 0 1 10 (127148088925996) false = box27686_19_gram1178_left := by decide +kernel

private def box27686_19_gram1178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1178_run0 0 0 1 10 (127148088925996) true).map Grid.toRows)
private def box27686_19_gram1178_right : Option (Grid 12) := box27686_19_gram1178_rightRows.map Grid.ofRows
private theorem box27686_19_gram1178_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1178_run0 0 0 1 10 (127148088925996) true = box27686_19_gram1178_right := by decide +kernel

private def box27686_19_gram1179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1178_left.bind (run row27686Orientation.signs 32 0xb062605250a1a091b281b198b09852b6b265b184b0849174b2a38193a98397839873b573a27382739173807387a18091ba81b781b4818741a341973190315031b398b19884a7917498a3b793b1938193978387a1a48153718741a341a940b39884a798a387a38193a983b08398735273a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_19_gram1179_run0 : Option (Grid 12) := box27686_19_gram1179_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1179_run0_eq : (box27686_19_gram1178_left.bind (run row27686Orientation.signs 32 0xb062605250a1a091b281b198b09852b6b265b184b0849174b2a38193a98397839873b573a27382739173807387a18091ba81b781b4818741a341973190315031b398b19884a7917498a3b793b1938193978387a1a48153718741a341a940b39884a798a387a38193a983b08398735273a073807387a175a1a471a371)) = box27686_19_gram1179_run0 := by decide +kernel

private def box27686_19_gram1179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1179_run0.bind (run row27686Orientation.signs 30 0xb062605250a1a091b281b198b09852b6b265b184b0849174b2a38193a98397839873b573a27382739173807387a18091ba81b781b4818741a3419731))).map Grid.toRows)
private def box27686_19_gram1179_run32 : Option (Grid 12) := box27686_19_gram1179_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1179_run32_eq : (box27686_19_gram1179_run0.bind (run row27686Orientation.signs 30 0xb062605250a1a091b281b198b09852b6b265b184b0849174b2a38193a98397839873b573a27382739173807387a18091ba81b781b4818741a3419731)) = box27686_19_gram1179_run32 := by decide +kernel

private theorem box27686_19_gram1179_run : box27686_19_gram1178_left.bind (run row27686Orientation.signs 62 0xb062605250a1a091b281b198b09852b6b265b184b0849174b2a38193a98397839873b573a27382739173807387a18091ba81b781b4818741a341973190315031b398b19884a7917498a3b793b1938193978387a1a48153718741a341a940b39884a798a387a38193a983b08398735273a073807387a175a1a471a371) = box27686_19_gram1179_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0xb062605250a1a091b281b198b09852b6b265b184b0849174b2a38193a98397839873b573a27382739173807387a18091ba81b781b4818741a341973190315031b398b19884a7917498a3b793b1938193978387a1a48153718741a341a940b39884a798a387a38193a983b08398735273a073807387a175a1a471a371 box27686_19_gram1179_run0_eq (box27686_19_gram1179_run32_eq)

def box27686_19_gram1179 : Tree 12 := .close 62 0xb062605250a1a091b281b198b09852b6b265b184b0849174b2a38193a98397839873b573a27382739173807387a18091ba81b781b4818741a341973190315031b398b19884a7917498a3b793b1938193978387a1a48153718741a341a940b39884a798a387a38193a983b08398735273a073807387a175a1a471a371
private theorem box27686_19_gram1179_checked : box27686_19_gram1179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1178_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1179_run (by decide +kernel)

private def box27686_19_gram1180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1178_right.bind (run row27686Orientation.signs 32 0xb78387a18741a940b398b79498a390a38193a940914098a390a38471a0515031a940984087a390a38193a98398735273a0738073847153718741a341a94084a7a67587a3a07375a1a471a0518741a341))).map Grid.toRows)
private def box27686_19_gram1180_run0 : Option (Grid 12) := box27686_19_gram1180_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1180_run0_eq : (box27686_19_gram1178_right.bind (run row27686Orientation.signs 32 0xb78387a18741a940b398b79498a390a38193a940914098a390a38471a0515031a940984087a390a38193a98398735273a0738073847153718741a341a94084a7a67587a3a07375a1a471a0518741a341)) = box27686_19_gram1180_run0 := by decide +kernel

private def box27686_19_gram1180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1180_run0.bind (run row27686Orientation.signs 8 0xb78387a18741a940b398b79498a390a3))).map Grid.toRows)
private def box27686_19_gram1180_run32 : Option (Grid 12) := box27686_19_gram1180_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1180_run32_eq : (box27686_19_gram1180_run0.bind (run row27686Orientation.signs 8 0xb78387a18741a940b398b79498a390a3)) = box27686_19_gram1180_run32 := by decide +kernel

private theorem box27686_19_gram1180_run : box27686_19_gram1178_right.bind (run row27686Orientation.signs 40 0xb78387a18741a940b398b79498a390a38193a940914098a390a38471a0515031a940984087a390a38193a98398735273a0738073847153718741a341a94084a7a67587a3a07375a1a471a0518741a341) = box27686_19_gram1180_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xb78387a18741a940b398b79498a390a38193a940914098a390a38471a0515031a940984087a390a38193a98398735273a0738073847153718741a341a94084a7a67587a3a07375a1a471a0518741a341 box27686_19_gram1180_run0_eq (box27686_19_gram1180_run32_eq)

private def box27686_19_gram1180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1180_run32 0 0 3 7 (46907084466528) false).map Grid.toRows)
private def box27686_19_gram1180_left : Option (Grid 12) := box27686_19_gram1180_leftRows.map Grid.ofRows
private theorem box27686_19_gram1180_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1180_run32 0 0 3 7 (46907084466528) false = box27686_19_gram1180_left := by decide +kernel

private def box27686_19_gram1180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1180_run32 0 0 3 7 (46907084466528) true).map Grid.toRows)
private def box27686_19_gram1180_right : Option (Grid 12) := box27686_19_gram1180_rightRows.map Grid.ofRows
private theorem box27686_19_gram1180_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1180_run32 0 0 3 7 (46907084466528) true = box27686_19_gram1180_right := by decide +kernel

private def box27686_19_gram1181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1180_left.bind (run row27686Orientation.signs 32 0x9562965296719571762192a0a94096b852b661a5917498a3b2a392a390a3a9839783b573a27352732173a073ba92b7927692a3414031a621862192a03270a94097409140b39861a5b265b79498a387a392a390a38193a9839783b573a273827352732173a073a65391436352a3715371437170313270))).map Grid.toRows)
private def box27686_19_gram1181_run0 : Option (Grid 12) := box27686_19_gram1181_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1181_run0_eq : (box27686_19_gram1180_left.bind (run row27686Orientation.signs 32 0x9562965296719571762192a0a94096b852b661a5917498a3b2a392a390a3a9839783b573a27352732173a073ba92b7927692a3414031a621862192a03270a94097409140b39861a5b265b79498a387a392a390a38193a9839783b573a273827352732173a073a65391436352a3715371437170313270)) = box27686_19_gram1181_run0 := by decide +kernel

private def box27686_19_gram1181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1181_run0.bind (run row27686Orientation.signs 27 0x9562965296719571762192a0a94096b852b661a5917498a3b2a392a390a3a9839783b573a27352732173a073ba92b7927692a3414031))).map Grid.toRows)
private def box27686_19_gram1181_run32 : Option (Grid 12) := box27686_19_gram1181_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1181_run32_eq : (box27686_19_gram1181_run0.bind (run row27686Orientation.signs 27 0x9562965296719571762192a0a94096b852b661a5917498a3b2a392a390a3a9839783b573a27352732173a073ba92b7927692a3414031)) = box27686_19_gram1181_run32 := by decide +kernel

private theorem box27686_19_gram1181_run : box27686_19_gram1180_left.bind (run row27686Orientation.signs 59 0x9562965296719571762192a0a94096b852b661a5917498a3b2a392a390a3a9839783b573a27352732173a073ba92b7927692a3414031a621862192a03270a94097409140b39861a5b265b79498a387a392a390a38193a9839783b573a273827352732173a073a65391436352a3715371437170313270) = box27686_19_gram1181_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x9562965296719571762192a0a94096b852b661a5917498a3b2a392a390a3a9839783b573a27352732173a073ba92b7927692a3414031a621862192a03270a94097409140b39861a5b265b79498a387a392a390a38193a9839783b573a273827352732173a073a65391436352a3715371437170313270 box27686_19_gram1181_run0_eq (box27686_19_gram1181_run32_eq)

def box27686_19_gram1181 : Tree 12 := .close 59 0x9562965296719571762192a0a94096b852b661a5917498a3b2a392a390a3a9839783b573a27352732173a073ba92b7927692a3414031a621862192a03270a94097409140b39861a5b265b79498a387a392a390a38193a9839783b573a273827352732173a073a65391436352a3715371437170313270
private theorem box27686_19_gram1181_checked : box27686_19_gram1181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1180_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1181_run (by decide +kernel)

private def box27686_19_gram1182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1180_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b792b562b781b2818261974086b996b8b398b19861a5b265b184917498a396a392a381939783b573a2738273527391732173b792967263524031a621862192a03270a9409740b39884a761a598a387a3b2a392a3b7938493b193a9839783a273827352732173a073a653914390436352a37163715371437170313270))).map Grid.toRows)
private def box27686_19_gram1182_run0 : Option (Grid 12) := box27686_19_gram1182_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1182_run0_eq : (box27686_19_gram1180_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b792b562b781b2818261974086b996b8b398b19861a5b265b184917498a396a392a381939783b573a2738273527391732173b792967263524031a621862192a03270a9409740b39884a761a598a387a3b2a392a3b7938493b193a9839783a273827352732173a073a653914390436352a37163715371437170313270)) = box27686_19_gram1182_run0 := by decide +kernel

private def box27686_19_gram1182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1182_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b792b562b781b2818261974086b996b8b398b19861a5b265b184917498a396a392a381939783b573a2738273527391732173b792967263524031a621))).map Grid.toRows)
private def box27686_19_gram1182_run32 : Option (Grid 12) := box27686_19_gram1182_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1182_run32_eq : (box27686_19_gram1182_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b792b562b781b2818261974086b996b8b398b19861a5b265b184917498a396a392a381939783b573a2738273527391732173b792967263524031a621)) = box27686_19_gram1182_run32 := by decide +kernel

private def box27686_19_gram1182_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1182_run32.bind (run row27686Orientation.signs 2 0xb265b573))).map Grid.toRows)
private def box27686_19_gram1182_run64 : Option (Grid 12) := box27686_19_gram1182_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1182_run64_eq : (box27686_19_gram1182_run32.bind (run row27686Orientation.signs 2 0xb265b573)) = box27686_19_gram1182_run64 := by decide +kernel

private theorem box27686_19_gram1182_run : box27686_19_gram1180_right.bind (run row27686Orientation.signs 66 0xb265b573b273b753b792b562b781b2818261974086b996b8b398b19861a5b265b184917498a396a392a381939783b573a2738273527391732173b792967263524031a621862192a03270a9409740b39884a761a598a387a3b2a392a3b7938493b193a9839783a273827352732173a073a653914390436352a37163715371437170313270) = box27686_19_gram1182_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0xb265b573b273b753b792b562b781b2818261974086b996b8b398b19861a5b265b184917498a396a392a381939783b573a2738273527391732173b792967263524031a621862192a03270a9409740b39884a761a598a387a3b2a392a3b7938493b193a9839783a273827352732173a073a653914390436352a37163715371437170313270 box27686_19_gram1182_run0_eq (run_from_eq row27686Orientation.signs 32 2 0xb265b573b273b753b792b562b781b2818261974086b996b8b398b19861a5b265b184917498a396a392a381939783b573a2738273527391732173b792967263524031a621 box27686_19_gram1182_run32_eq (box27686_19_gram1182_run64_eq))

def box27686_19_gram1182 : Tree 12 := .close 66 0xb265b573b273b753b792b562b781b2818261974086b996b8b398b19861a5b265b184917498a396a392a381939783b573a2738273527391732173b792967263524031a621862192a03270a9409740b39884a761a598a387a3b2a392a3b7938493b193a9839783a273827352732173a073a653914390436352a37163715371437170313270
private theorem box27686_19_gram1182_checked : box27686_19_gram1182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1180_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1182_run (by decide +kernel)

def box27686_19_gram1180 : Tree 12 := .split 40 0xb78387a18741a940b398b79498a390a38193a940914098a390a38471a0515031a940984087a390a38193a98398735273a0738073847153718741a341a94084a7a67587a3a07375a1a471a0518741a341 3 7 (46907084466528) box27686_19_gram1181 box27686_19_gram1182
private theorem box27686_19_gram1180_checked : box27686_19_gram1180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1178_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1180_run box27686_19_gram1180_left_eq box27686_19_gram1180_right_eq box27686_19_gram1181_checked box27686_19_gram1182_checked

def box27686_19_gram1178 : Tree 12 := .split 28 0x8493819398738471984084a78793849380739871a9409740914087a32173a0736372a34150419731403132709143a4715471a37143717031 1 10 (127148088925996) box27686_19_gram1179 box27686_19_gram1180
private theorem box27686_19_gram1178_checked : box27686_19_gram1178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1176_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1178_run box27686_19_gram1178_left_eq box27686_19_gram1178_right_eq box27686_19_gram1179_checked box27686_19_gram1180_checked

def box27686_19_gram1176 : Tree 12 := .split 1 0x9230 1 7 (-81242858479229) box27686_19_gram1177 box27686_19_gram1178
private theorem box27686_19_gram1176_checked : box27686_19_gram1176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1175_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1176_run box27686_19_gram1176_left_eq box27686_19_gram1176_right_eq box27686_19_gram1177_checked box27686_19_gram1178_checked

private def box27686_19_gram1183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1175_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_19_gram1183_run0 : Option (Grid 12) := box27686_19_gram1183_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1183_run0_eq : (box27686_19_gram1175_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_19_gram1183_run0 := by decide +kernel

private theorem box27686_19_gram1183_run : box27686_19_gram1175_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_19_gram1183_run0 :=
  box27686_19_gram1183_run0_eq

private def box27686_19_gram1183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1183_run0 0 0 1 7 (-81242858479229) false).map Grid.toRows)
private def box27686_19_gram1183_left : Option (Grid 12) := box27686_19_gram1183_leftRows.map Grid.ofRows
private theorem box27686_19_gram1183_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1183_run0 0 0 1 7 (-81242858479229) false = box27686_19_gram1183_left := by decide +kernel

private def box27686_19_gram1183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1183_run0 0 0 1 7 (-81242858479229) true).map Grid.toRows)
private def box27686_19_gram1183_right : Option (Grid 12) := box27686_19_gram1183_rightRows.map Grid.ofRows
private theorem box27686_19_gram1183_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1183_run0 0 0 1 7 (-81242858479229) true = box27686_19_gram1183_right := by decide +kernel

private def box27686_19_gram1184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1183_left.bind (run row27686Orientation.signs 27 0x71a8879381939873917397319174978387a1819391739174978387a18193987398719740914087a3a34140319143a471437197317031))).map Grid.toRows)
private def box27686_19_gram1184_run0 : Option (Grid 12) := box27686_19_gram1184_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1184_run0_eq : (box27686_19_gram1183_left.bind (run row27686Orientation.signs 27 0x71a8879381939873917397319174978387a1819391739174978387a18193987398719740914087a3a34140319143a471437197317031)) = box27686_19_gram1184_run0 := by decide +kernel

private theorem box27686_19_gram1184_run : box27686_19_gram1183_left.bind (run row27686Orientation.signs 27 0x71a8879381939873917397319174978387a1819391739174978387a18193987398719740914087a3a34140319143a471437197317031) = box27686_19_gram1184_run0 :=
  box27686_19_gram1184_run0_eq

def box27686_19_gram1184 : Tree 12 := .close 27 0x71a8879381939873917397319174978387a1819391739174978387a18193987398719740914087a3a34140319143a471437197317031
private theorem box27686_19_gram1184_checked : box27686_19_gram1184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1183_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1184_run (by decide +kernel)

private def box27686_19_gram1185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1183_right.bind (run row27686Orientation.signs 29 0x81939873984084a7879384939840849384a0974091408430981087a3a0738073a3414031327087a3975395439143a4715471a371637143717031))).map Grid.toRows)
private def box27686_19_gram1185_run0 : Option (Grid 12) := box27686_19_gram1185_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1185_run0_eq : (box27686_19_gram1183_right.bind (run row27686Orientation.signs 29 0x81939873984084a7879384939840849384a0974091408430981087a3a0738073a3414031327087a3975395439143a4715471a371637143717031)) = box27686_19_gram1185_run0 := by decide +kernel

private theorem box27686_19_gram1185_run : box27686_19_gram1183_right.bind (run row27686Orientation.signs 29 0x81939873984084a7879384939840849384a0974091408430981087a3a0738073a3414031327087a3975395439143a4715471a371637143717031) = box27686_19_gram1185_run0 :=
  box27686_19_gram1185_run0_eq

private def box27686_19_gram1185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1185_run0 0 0 1 10 (127148088925996) false).map Grid.toRows)
private def box27686_19_gram1185_left : Option (Grid 12) := box27686_19_gram1185_leftRows.map Grid.ofRows
private theorem box27686_19_gram1185_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1185_run0 0 0 1 10 (127148088925996) false = box27686_19_gram1185_left := by decide +kernel

private def box27686_19_gram1185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1185_run0 0 0 1 10 (127148088925996) true).map Grid.toRows)
private def box27686_19_gram1185_right : Option (Grid 12) := box27686_19_gram1185_rightRows.map Grid.ofRows
private theorem box27686_19_gram1185_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1185_run0 0 0 1 10 (127148088925996) true = box27686_19_gram1185_right := by decide +kernel

private def box27686_19_gram1186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1185_left.bind (run row27686Orientation.signs 22 0x91a8a9748193a98397839873917387a1a481a341973184a791748193978387a1917481939783987387a1a471))).map Grid.toRows)
private def box27686_19_gram1186_run0 : Option (Grid 12) := box27686_19_gram1186_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1186_run0_eq : (box27686_19_gram1185_left.bind (run row27686Orientation.signs 22 0x91a8a9748193a98397839873917387a1a481a341973184a791748193978387a1917481939783987387a1a471)) = box27686_19_gram1186_run0 := by decide +kernel

private theorem box27686_19_gram1186_run : box27686_19_gram1185_left.bind (run row27686Orientation.signs 22 0x91a8a9748193a98397839873917387a1a481a341973184a791748193978387a1917481939783987387a1a471) = box27686_19_gram1186_run0 :=
  box27686_19_gram1186_run0_eq

def box27686_19_gram1186 : Tree 12 := .close 22 0x91a8a9748193a98397839873917387a1a481a341973184a791748193978387a1917481939783987387a1a471
private theorem box27686_19_gram1186_checked : box27686_19_gram1186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1185_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1186_run (by decide +kernel)

private def box27686_19_gram1187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1185_right.bind (run row27686Orientation.signs 27 0x9783769287a192a0a94098a392a38193a0515031a9409840a983a273a0738073847153718741a341a67587a375a1a4718471a051a341))).map Grid.toRows)
private def box27686_19_gram1187_run0 : Option (Grid 12) := box27686_19_gram1187_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1187_run0_eq : (box27686_19_gram1185_right.bind (run row27686Orientation.signs 27 0x9783769287a192a0a94098a392a38193a0515031a9409840a983a273a0738073847153718741a341a67587a375a1a4718471a051a341)) = box27686_19_gram1187_run0 := by decide +kernel

private theorem box27686_19_gram1187_run : box27686_19_gram1185_right.bind (run row27686Orientation.signs 27 0x9783769287a192a0a94098a392a38193a0515031a9409840a983a273a0738073847153718741a341a67587a375a1a4718471a051a341) = box27686_19_gram1187_run0 :=
  box27686_19_gram1187_run0_eq

private def box27686_19_gram1187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1187_run0 0 0 3 7 (58801540595514) false).map Grid.toRows)
private def box27686_19_gram1187_left : Option (Grid 12) := box27686_19_gram1187_leftRows.map Grid.ofRows
private theorem box27686_19_gram1187_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1187_run0 0 0 3 7 (58801540595514) false = box27686_19_gram1187_left := by decide +kernel

private def box27686_19_gram1187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1187_run0 0 0 3 7 (58801540595514) true).map Grid.toRows)
private def box27686_19_gram1187_right : Option (Grid 12) := box27686_19_gram1187_rightRows.map Grid.ofRows
private theorem box27686_19_gram1187_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1187_run0 0 0 3 7 (58801540595514) true = box27686_19_gram1187_right := by decide +kernel

private def box27686_19_gram1188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1187_left.bind (run row27686Orientation.signs 32 0x86b996b898b696a59571a621862186b961a5917498a396a3a9839783a27382732173a6539672635287a18741a3413270a94092a38493819352739143904363725371437170313270))).map Grid.toRows)
private def box27686_19_gram1188_run0 : Option (Grid 12) := box27686_19_gram1188_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1188_run0_eq : (box27686_19_gram1187_left.bind (run row27686Orientation.signs 32 0x86b996b898b696a59571a621862186b961a5917498a396a3a9839783a27382732173a6539672635287a18741a3413270a94092a38493819352739143904363725371437170313270)) = box27686_19_gram1188_run0 := by decide +kernel

private def box27686_19_gram1188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1188_run0.bind (run row27686Orientation.signs 4 0x86b996b898b696a5))).map Grid.toRows)
private def box27686_19_gram1188_run32 : Option (Grid 12) := box27686_19_gram1188_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1188_run32_eq : (box27686_19_gram1188_run0.bind (run row27686Orientation.signs 4 0x86b996b898b696a5)) = box27686_19_gram1188_run32 := by decide +kernel

private theorem box27686_19_gram1188_run : box27686_19_gram1187_left.bind (run row27686Orientation.signs 36 0x86b996b898b696a59571a621862186b961a5917498a396a3a9839783a27382732173a6539672635287a18741a3413270a94092a38493819352739143904363725371437170313270) = box27686_19_gram1188_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x86b996b898b696a59571a621862186b961a5917498a396a3a9839783a27382732173a6539672635287a18741a3413270a94092a38493819352739143904363725371437170313270 box27686_19_gram1188_run0_eq (box27686_19_gram1188_run32_eq)

def box27686_19_gram1188 : Tree 12 := .close 36 0x86b996b898b696a59571a621862186b961a5917498a396a3a9839783a27382732173a6539672635287a18741a3413270a94092a38493819352739143904363725371437170313270
private theorem box27686_19_gram1188_checked : box27686_19_gram1188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1187_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1188_run (by decide +kernel)

private def box27686_19_gram1189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1187_right.bind (run row27686Orientation.signs 32 0x21b661a5b175b573b562b162b781b281a621b19882a761a5b184917498a3b2a3b79381939783b183a2738273527391732173a653635287a18741a34184a03270a940b39898a3849381939783527391738073914390436372a371537143717031))).map Grid.toRows)
private def box27686_19_gram1189_run0 : Option (Grid 12) := box27686_19_gram1189_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1189_run0_eq : (box27686_19_gram1187_right.bind (run row27686Orientation.signs 32 0x21b661a5b175b573b562b162b781b281a621b19882a761a5b184917498a3b2a3b79381939783b183a2738273527391732173a653635287a18741a34184a03270a940b39898a3849381939783527391738073914390436372a371537143717031)) = box27686_19_gram1189_run0 := by decide +kernel

private def box27686_19_gram1189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1189_run0.bind (run row27686Orientation.signs 16 0x21b661a5b175b573b562b162b781b281a621b19882a761a5b184917498a3b2a3))).map Grid.toRows)
private def box27686_19_gram1189_run32 : Option (Grid 12) := box27686_19_gram1189_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1189_run32_eq : (box27686_19_gram1189_run0.bind (run row27686Orientation.signs 16 0x21b661a5b175b573b562b162b781b281a621b19882a761a5b184917498a3b2a3)) = box27686_19_gram1189_run32 := by decide +kernel

private theorem box27686_19_gram1189_run : box27686_19_gram1187_right.bind (run row27686Orientation.signs 48 0x21b661a5b175b573b562b162b781b281a621b19882a761a5b184917498a3b2a3b79381939783b183a2738273527391732173a653635287a18741a34184a03270a940b39898a3849381939783527391738073914390436372a371537143717031) = box27686_19_gram1189_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x21b661a5b175b573b562b162b781b281a621b19882a761a5b184917498a3b2a3b79381939783b183a2738273527391732173a653635287a18741a34184a03270a940b39898a3849381939783527391738073914390436372a371537143717031 box27686_19_gram1189_run0_eq (box27686_19_gram1189_run32_eq)

def box27686_19_gram1189 : Tree 12 := .close 48 0x21b661a5b175b573b562b162b781b281a621b19882a761a5b184917498a3b2a3b79381939783b183a2738273527391732173a653635287a18741a34184a03270a940b39898a3849381939783527391738073914390436372a371537143717031
private theorem box27686_19_gram1189_checked : box27686_19_gram1189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1187_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1189_run (by decide +kernel)

def box27686_19_gram1187 : Tree 12 := .split 27 0x9783769287a192a0a94098a392a38193a0515031a9409840a983a273a0738073847153718741a341a67587a375a1a4718471a051a341 3 7 (58801540595514) box27686_19_gram1188 box27686_19_gram1189
private theorem box27686_19_gram1187_checked : box27686_19_gram1187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1185_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1187_run box27686_19_gram1187_left_eq box27686_19_gram1187_right_eq box27686_19_gram1188_checked box27686_19_gram1189_checked

def box27686_19_gram1185 : Tree 12 := .split 29 0x81939873984084a7879384939840849384a0974091408430981087a3a0738073a3414031327087a3975395439143a4715471a371637143717031 1 10 (127148088925996) box27686_19_gram1186 box27686_19_gram1187
private theorem box27686_19_gram1185_checked : box27686_19_gram1185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1183_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1185_run box27686_19_gram1185_left_eq box27686_19_gram1185_right_eq box27686_19_gram1186_checked box27686_19_gram1187_checked

def box27686_19_gram1183 : Tree 12 := .split 1 0x9230 1 7 (-81242858479229) box27686_19_gram1184 box27686_19_gram1185
private theorem box27686_19_gram1183_checked : box27686_19_gram1183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1175_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1183_run box27686_19_gram1183_left_eq box27686_19_gram1183_right_eq box27686_19_gram1184_checked box27686_19_gram1185_checked

def box27686_19_gram1175 : Tree 12 := .split 4 0xa051507375a1a941 3 7 (52854312531021) box27686_19_gram1176 box27686_19_gram1183
theorem box27686_19_gram1175_checked : box27686_19_gram1175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1174_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1175_run box27686_19_gram1175_left_eq box27686_19_gram1175_right_eq box27686_19_gram1176_checked box27686_19_gram1183_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
